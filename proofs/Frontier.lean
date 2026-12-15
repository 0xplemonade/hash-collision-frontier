import Spec
import Encoding
import Permutation
namespace HashFrontier.D1
open Sha2 Spec

private theorem segment {w : Nat} {W V : Nat → BitVec w} {f g} {iv : Sha2State w}
    (t d : Nat) (hd : d ≤ 8) (l : sha2Run f g iv W t = sha2Run f g iv V t)
    (r : sha2Run f g iv W (t+d) = sha2Run f g iv V (t+d)) :
    ∀ j, j < d → W (t+j) = V (t+j) := by
    have shift (U : Nat → BitVec w) (n : Nat) :
        sha2Run f g iv U (t+n) = sha2Run (fun i => f (t+i)) g (sha2Run f g iv U t) (fun i => U (t+i)) n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        conv => rhs; rw [sha2Run, ← ih]
        rfl
    rw [shift W d, shift V d, l] at r
    exact sha2_all_width_no_lc_le_8 _ _ _ _ _ d hd r

/-- Three full-state observations determine a schedule, at any offset. -/
theorem unique {w : Nat} {σ₀ σ₁ : BitVec w → BitVec w} {W V : Nat → BitVec w}
    {f g} {iv : Sha2State w} (hw : IsSha2Schedule σ₀ σ₁ W) (hv : IsSha2Schedule σ₀ σ₁ V)
    (s : Nat) (a : sha2Run f g iv W s = sha2Run f g iv V s)
    (b : sha2Run f g iv W (s+8) = sha2Run f g iv V (s+8))
    (c : sha2Run f g iv W (s+16) = sha2Run f g iv V (s+16)) : W = V := by
  have window : ∀ j, j < 16 → W (s+j) = V (s+j) := by
    intro j hj
    by_cases h : j < 8
    · exact segment s 8 (by decide) a b j h
    · rw [show s+j = s+8+(j-8) by omega]
      exact segment (s+8) 8 (by decide) b c (j-8) (by omega)
  funext t
  by_cases h : t < s
  · rw [show t = s-(s-t) by omega]
    exact sha2_16_zeros_forces_equal_bwd W V hw hv s window _ (by omega)
  · rw [show t = s+(t-s) by omega]
    exact sha2_16_zeros_forces_equal_fwd W V hw hv s window _

-- Each of eight independent three-bit fields holds equality flags at
-- positions i, i+8 and i+16. Independence is syntactic, not probabilistic.
abbrev Mask := Fin 8 → Fin 8
def hit (m : Mask) (i : Fin 8) (k : Fin 3) := (m i).val.testBit k.val = true
def old (m : Mask) := ∃ j : Fin 8, ∀ i k, j.val ≤ i.val + 8*k.val →
  i.val + 8*k.val ≤ j.val+16 → hit m i k
def banned (m : Mask) := ∃ i, m i = 7

def occurs (m : Mask) := ∃ (x y : Block) (s : Nat), x ≠ y ∧ s+23 ≤ 64 ∧
  ∀ i k, hit m i k ↔ Spec.trace x (s+i.val+8*k.val) = Spec.trace y (s+i.val+8*k.val)

private theorem valid (b : Block) : IsSha2Schedule s0 s1 (words b) := by
  intro t ht
  unfold words
  rw [sha2Sched]
  split <;> first | omega | rfl

private theorem distinct {x y : Block} (h : x ≠ y) : words x ≠ words y := by
  intro he
  apply h
  funext j
  have hj := congrFun he j.val
  simpa only [words, sha2Sched, j.isLt, ↓reduceDIte, Nat.mod_eq_of_lt j.isLt] using hj

/-- D1: strict gain on full-state equality masks for the SHA-256 block trace. -/
theorem cover : Gain occurs old banned ∧
    (∀ m, ¬ banned m ↔ ∀ i, (m i).val < 7) ∧
    (∀ j : Fin 24, ∃ i : Fin 8, ∃ k : Fin 3, j.val = i.val + 8*k.val) ∧
    8^8 - 7^8 = 11012415 := by
  have bits : ∀ a : Fin 8, a = 7 ↔ ∀ k : Fin 3, a.val.testBit k.val = true := by decide
  refine ⟨⟨?_, ?_, ?_⟩, ?_, by decide, by decide⟩
  · rintro m ⟨i, hi⟩ ⟨x,y,s,ne,_,h⟩
    have e k := (h i k).mp ((bits _).mp hi k)
    have he := unique (valid x) (valid y) (s+i.val) (e 0) (e 1) (e 2)
    exact distinct ne he
  · rintro m ⟨j,h⟩
    exact ⟨j, (bits _).mpr fun k => h j k (by omega) (by omega)⟩
  · refine ⟨fun i => if i = 0 then 7 else 0, ⟨0, rfl⟩, ?_⟩
    rintro ⟨j,h⟩
    exact absurd (h 1 1 (by omega) (by omega)) (by unfold hit; decide)
  · intro m
    simp only [banned, not_exists]
    exact forall_congr' fun i => by omega

-- Transfer check on the archive's raw 24-step compression example.
private def raw (m : List UInt32) : Block := fun i => (m.getD i.val 0).toBitVec
#guard M1_24 != M2_24 && sha 24 (raw M1_24) == be (H24_256.flatMap fun x => (le 4 x.toNat).reverse) &&
  sha 24 (raw M1_24) == sha 24 (raw M2_24)
#print axioms cover
end HashFrontier.D1

namespace HashFrontier.D2
open Sha2 Spec D1

-- No finite horizon is needed for the logic of incomplete observations.
abbrev Marks := Nat → Prop
def fill (p : Marks) (i : Nat) : Prop :=
  ∃ a b, p a ∧ p b ∧ a ≤ i ∧ i ≤ b ∧ b ≤ a+8
def triple (p : Marks) := ∃ i, p i ∧ p (i+8) ∧ p (i+16)
def obeys (p : Marks) := (∀ i, fill p i → p i) ∧ ¬ triple p
def fits (yes no p : Marks) := (∀ i, yes i → p i) ∧ (∀ i, no i → ¬p i)
def reject (yes no : Marks) := (∃ i, fill yes i ∧ no i) ∨ triple (fill yes)

private theorem keep {p : Marks} {i} (h : p i) : fill p i :=
  ⟨i,i,h,h,Nat.le_refl i,Nat.le_refl i,by omega⟩

-- If two filled intervals almost touch, their nearest original endpoints
-- suffice to fill the gap. Thus no fixed-point iteration is needed.
private theorem once (p : Marks) (i) : fill (fill p) i → fill p i := by
  rintro ⟨x,y,⟨a,b,ha,hb,_,_,_⟩,⟨c,d,hc,hd,_,_,_⟩,_,_,_⟩
  by_cases l : i ≤ b
  · exact ⟨a,b,ha,hb,by omega,l,by omega⟩
  by_cases r : c ≤ i
  · exact ⟨c,d,hc,hd,r,by omega,by omega⟩
  exact ⟨b,c,hb,hc,by omega,by omega,by omega⟩

private theorem completion (yes no : Marks) :
    ¬ reject yes no ↔ ∃ p, obeys p ∧ fits yes no p := by
  constructor
  · intro h
    exact ⟨fill yes, ⟨once yes, fun t => h (.inr t)⟩,
      fun _ => keep, fun i n f => h (.inl ⟨i,f,n⟩)⟩
  · rintro ⟨p,⟨closed,short⟩,inc,exc⟩
    have forced : ∀ i, fill yes i → p i := by
      rintro i ⟨a,b,ha,hb,h⟩
      exact closed i ⟨a,b,inc a ha,inc b hb,h⟩
    rintro (⟨i,f,n⟩ | ⟨i,a,b,c⟩)
    · exact exc i n (forced i f)
    · exact short ⟨i,forced _ a,forced _ b,forced _ c⟩

private theorem states {w : Nat} {σ₀ σ₁ : BitVec w → BitVec w} {W V : Nat → BitVec w}
    {f g} {iv : Sha2State w} (hw : IsSha2Schedule σ₀ σ₁ W) (hv : IsSha2Schedule σ₀ σ₁ V)
    (ne : W ≠ V) (s : Nat) :
    obeys (fun i => sha2Run f g iv W (s+i) = sha2Run f g iv V (s+i)) := by
  constructor
  · rintro i ⟨a,b,l,r,lo,hi,gap⟩
    have wordsEq := segment (s+a) (b-a) (by omega) l (by
      rw [show s+a+(b-a) = s+b by omega]; exact r)
    have eq (j : Nat) (hj : j ≤ b-a) :
        sha2Run f g iv W (s+a+j) = sha2Run f g iv V (s+a+j) := by
      induction j with
      | zero => exact l
      | succ j ih => rw [Nat.add_succ, sha2Run, sha2Run, ih (by omega), wordsEq j (by omega)]
    rw [show s+i = s+a+(i-a) by omega]
    exact eq _ (by omega)
  · rintro ⟨i,a,b,c⟩
    exact ne (D1.unique hw hv (s+i) a (by simpa only [Nat.add_assoc] using b)
      (by simpa only [Nat.add_assoc] using c))

-- Same fixed-IV trace as the shared digest. Unmentioned positions are free.
def observed (yes no : Marks) := ∃ (x y : Block) (s : Nat), x ≠ y ∧
  (∀ i, yes i ∨ no i → s+i ≤ 64) ∧
  fits yes no (fun i => Spec.trace x (s+i) = Spec.trace y (s+i))

def flags (m : Mask) (v : Bool) (t : Nat) :=
  ∃ i : Fin 8, ∃ k : Fin 3, t = i.val+8*k.val ∧ (m i).val.testBit k.val = v
def excluded (m : Mask) := reject (flags m true) (flags m false)

/-- Exact for the rules; one-way for actual SHA-256. Compare on D1's masks. -/
theorem cover :
    (∀ yes no, ¬ reject yes no ↔ ∃ p, obeys p ∧ fits yes no p) ∧
    (∀ yes no, observed yes no → ¬ reject yes no) ∧
    Gain occurs banned excluded := by
  have sound : ∀ yes no, observed yes no → ¬ reject yes no := by
    rintro yes no ⟨x,y,s,ne,_,h⟩
    exact (completion yes no).mpr ⟨_,states (valid x) (valid y) (distinct ne) s,h⟩
  refine ⟨completion, sound, ?_, ?_, ?_⟩
  · rintro m bad ⟨x,y,s,ne,endAt,h⟩
    apply sound _ _ ⟨x,y,s,ne,?_,?_,?_⟩ bad
    · rintro i (⟨a,b,rfl,_⟩ | ⟨a,b,rfl,_⟩) <;> omega
    · rintro _ ⟨a,b,rfl,f⟩
      rw [← Nat.add_assoc]; exact (h a b).mp f
    · rintro _ ⟨a,b,rfl,f⟩ e
      rw [← Nat.add_assoc] at e
      have ht := (h a b).mpr e
      unfold hit at ht
      simp [f] at ht
  · rintro m ⟨i,hi⟩
    have all (k : Fin 3) : fill (flags m true) (i.val+8*k.val) := by
      apply keep
      exact ⟨i,k,rfl,by rw [hi]; revert k; decide⟩
    exact .inr ⟨i.val, all 0, all 1, all 2⟩
  · let m : Mask := fun i => if i = 0 ∨ i = 2 then 1 else 0
    refine ⟨m, .inl ⟨1,⟨0,2,⟨0,0,rfl,by unfold m; decide⟩,⟨2,0,rfl,by unfold m; decide⟩,by decide,by decide,by decide⟩,
      ⟨1,0,rfl,by unfold m; decide⟩⟩, ?_⟩
    unfold banned m
    decide

-- These examples test the rule boundary, not SHA-256 reachability.
example : reject (fun t => t = 0 ∨ t = 8) (· = 1) :=
  .inl ⟨1, ⟨0,8,.inl rfl,.inr rfl,by decide,by decide,by decide⟩,rfl⟩

example : ¬ reject (fun t => t = 0 ∨ t = 9) (· = 1) := by
  apply (completion _ _).mpr
  refine ⟨fun t => t = 0 ∨ t = 9, ⟨?_, ?_⟩, fun _ h => h, ?_⟩
  · rintro i ⟨a,b,_,_,_,_,_⟩; omega
  · rintro ⟨i,_,_,_⟩; omega
  · intro i; omega

-- The shorter raw record has matching endpoints and an interior difference.
private def agrees (i : Nat) := decide (Spec.trace (raw M1_24) i = Spec.trace (raw M2_24) i)
#guard agrees 0 && agrees 24 && !agrees 8
#guard (List.range 25).all fun i => (List.range 9).all fun d =>
  i+d > 24 || !(agrees i && agrees (i+d)) || (List.range d).all fun j => agrees (i+j)

#print axioms cover
end HashFrontier.D2

namespace HashFrontier.D3
open Spec Blake3

-- A reading observes either, both or neither member of an XOR pair.
abbrev Reading := Option Bool × Option Bool
abbrev Record (I : Type) := I → Reading
abbrev Bits (I : Type) := I → Bool × Bool
variable {I : Type}

def accepts (r : Reading) (x : Bool × Bool) :=
  (r.1.getD x.1 == x.1) && (r.2.getD x.2 == x.2)
def clash (d : Bool) : Reading → Bool
  | (some a, some b) => (a ^^ b) != d
  | _ => false
def conflict (d : I → Bool) (r : Record I) := ∃ i, clash (d i) (r i) = true
abbrev Free (r : Record I) := { i // r i = (none, none) }
def fits (r : Record I) (x : Bits I) := ∀ i, accepts (r i) (x i) = true
def folded (x : Bits I) (i : I) := (x i).1 ^^ (x i).2

private def pick (r : Reading) (d u : Bool) :=
  let a := r.1.getD (r.2.elim u (· ^^ d))
  (a, a ^^ d)

private theorem cell (r : Reading) : ∀ d a b u : Bool,
    (accepts r (a,b) = true ∧ (a ^^ b) = d ∧ (r = (none,none) → a = u)) ↔
    (clash d r = false ∧ (a,b) = pick r d u) := by
  rcases r with ⟨_ | (_ | _), _ | (_ | _)⟩ <;> decide

/-- One completion per assignment to the untouched pairs, or none on conflict. -/
def Exact (d : I → Bool) (r : Record I) :=
  ∀ u : Free r → Bool, ∃ chosen : Bits I, ∀ x : Bits I,
    (fits r x ∧ folded x = d ∧ ∀ i : Free r, (x i.val).1 = u i) ↔
    (¬ conflict d r ∧ x = chosen)

private theorem exactFold (d : I → Bool) (r : Record I) : Exact d r := by
  intro u
  let v (i : I) := if h : r i = (none,none) then u ⟨i,h⟩ else false
  refine ⟨fun i => pick (r i) (d i) (v i), fun x => ?_⟩
  constructor
  · rintro ⟨obs,out,pins⟩
    have each (i : I) := (cell (r i) (d i) (x i).1 (x i).2 (v i)).mp
      ⟨obs i, congrFun out i, fun h => by simpa [v,h] using pins ⟨i,h⟩⟩
    exact ⟨fun ⟨i,h⟩ => Bool.false_ne_true ((each i).1.symm.trans h),
           funext fun i => (each i).2⟩
  · rintro ⟨ok,rfl⟩
    have each (i : I) := (cell (r i) (d i) (pick (r i) (d i) (v i)).1
      (pick (r i) (d i) (v i)).2 (v i)).mpr ⟨Bool.eq_false_iff.mpr (fun h => ok ⟨i,h⟩), rfl⟩
    exact ⟨fun i => (each i).1, funext fun i => (each i).2.1,
      fun i => by simpa [v,i.property] using (each i.val).2.2 i.property⟩

-- Check the wire encoding via the shared width-parametric law in `Encoding`.
abbrev Pos := Fin 8 × Fin 32
def state (v : St16) (i : Pos) :=
  let w := lanes v i.1
  (w.1.toBitVec.getLsbD i.2.val, w.2.toBitVec.getLsbD i.2.val)
def delta (x y : St16) (i : Pos) :=
  ((state x i).1 ^^ (state y i).1, (state x i).2 ^^ (state y i).2)

def observed (r : Record Pos) := ∃ x y, x ≠ y ∧ H3 x = H3 y ∧
  fits r (delta (blakeState 3 x) (blakeState 3 y))
def excluded := conflict (fun _ : Pos => false)
def old (r : Record Pos) := ∃ w : Fin 8,
  ((∀ b, (r (w,b)).1 = some false) ∧ ∃ b, (r (w,b)).2 = some true) ∨
  ((∀ b, (r (w,b)).2 = some false) ∧ ∃ b, (r (w,b)).1 = some true)

/-- W1 for arbitrary bit-pair observations; sound for actual one-block H3. -/
theorem cover : (∀ (J : Type) (d : J → Bool) (r : Record J), Exact d r) ∧
    (∀ x y, wire (foldWords x) = wire (foldWords y) ↔ folded (delta x y) = fun _ => false) ∧
    Gain observed old excluded := by
  have link (x y : St16) : wire (foldWords x) = wire (foldWords y) ↔
      folded (delta x y) = fun _ => false := by
    have parity : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) ↔ ((a ^^ c) ^^ (b ^^ d)) = false := by decide
    have bit (i : Pos) : (foldWords x i.1).toBitVec.getLsbD i.2.val =
        (foldWords y i.1).toBitVec.getLsbD i.2.val ↔ folded (delta x y) i = false := by
      simp only [foldWords, UInt32.toBitVec_xor, BitVec.getLsbD_xor]
      exact parity _ _ _ _
    constructor
    · intro h; funext i; apply (bit i).mp; rw [Encoding.wire_inj h]
    · intro h; apply congrArg wire; funext w
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq
      intro b hb; exact (bit (w,⟨b,hb⟩)).mpr (congrFun h _)
  refine ⟨fun _ => exactFold, link, ?_, ?_, ?_⟩
  · rintro r ⟨i,bad⟩ ⟨x,y,_,eq,h⟩
    let v := delta (blakeState 3 x) (blakeState 3 y) i
    have same := (link (blakeState 3 x) (blakeState 3 y)).mp eq
    have ok := (cell (r i) false v.1 v.2 v.1).mp ⟨h i, congrFun same i, fun _ => rfl⟩
    exact Bool.false_ne_true (ok.1.symm.trans bad)
  · rintro r ⟨w,(⟨z,b,h⟩ | ⟨z,b,h⟩)⟩
    · have e : r (w,b) = (some false,some true) := Prod.ext (z b) h
      exact ⟨(w,b), by rw [e]; rfl⟩
    · have e : r (w,b) = (some true,some false) := Prod.ext h (z b)
      exact ⟨(w,b), by rw [e]; rfl⟩
  · let r : Record Pos := fun i => if i = (0,0) then (some true,some false) else (none,none)
    refine ⟨r, ⟨(0,0),rfl⟩, ?_⟩
    rintro ⟨w,(⟨z,_⟩ | ⟨z,_⟩)⟩ <;> have := z 1 <;> simp [r] at this

#print axioms cover
end HashFrontier.D3

namespace HashFrontier.D4
open Spec Keccak

private theorem size (m : Msg 135) : (spongePad m).length = 136 := by
  have := m.property; unfold spongePad; split <;> simp <;> omega

-- At the longer message's delimiter, the shorter one has zero or 0x80.
private theorem shorter {x y : Msg 135} (lt : x.val.length < y.val.length) :
    spongePad x ≠ spongePad y := by
  intro h
  have := y.property
  have e := congrArg (·[y.val.length]?) h
  unfold spongePad at e
  rw [List.getElem?_append_right (Nat.le_of_lt lt), List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, ite_eq_right (show x.val.length ≠ 135 by omega)] at e
  by_cases k : y.val.length = 135
  · rw [ite_eq_left k, List.getElem?_append_right (by simp; omega)] at e
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil] at e
    rw [show y.val.length - x.val.length - (1 + (134-x.val.length)) = 0 by omega] at e
    exact (by decide : (128:UInt8) ≠ 134) (Option.some.inj e)
  · rw [ite_eq_right k, List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_replicate, ite_eq_left (by simp; omega)] at e
    exact (by decide : (0:UInt8) ≠ 6) (Option.some.inj e)

private theorem input {x y : Msg 135} (h : absorb x = absorb y) : x = y := by
  have words := List.map_inj_left.mp (List.append_cancel_right h)
  have e : spongePad x = spongePad y := by
    apply List.ext_getElem?; intro i
    by_cases hi : i < 136
    · have w := Encoding.load_le_u64_inj (by simp [size]; omega) (by simp [size]; omega)
        (words (i/8) (List.mem_range.mpr (by omega)))
      have u := congrArg (·[i%8]?) w
      simpa only [List.getElem?_take,ite_eq_left (Nat.mod_lt i (by decide : 0 < 8)),
        List.getElem?_drop,show 8*(i/8)+i%8 = i by omega] using u
    · simp [List.getElem?_eq_none (show (spongePad x).length ≤ i by rw [size]; omega),
        List.getElem?_eq_none (show (spongePad y).length ≤ i by rw [size]; omega)]
  exact Subtype.ext (List.append_inj_left e (Nat.le_antisymm
    (Nat.le_of_not_gt fun k => shorter k e.symm) (Nat.le_of_not_gt fun k => shorter k e)))

def aliasAt (cs : List UInt64) := ∃ x y, x ≠ y ∧ cs.foldl kRound (absorb x) = cs.foldl kRound (absorb y)

theorem spongeState_length (r : Nat) (m : Msg 135) : (spongeState r m).length = 25 := by
  have step (cs : List UInt64) (a : List UInt64) (ha : a.length = 25) :
      (cs.foldl kRound a).length = 25 := by
    induction cs generalizing a with
    | nil => exact ha
    | cons rc cs ih => exact ih _ rfl
  exact step (rcGenAux r 1) (absorb m) rfl

theorem cover : Gain aliasAt (· = []) (fun _ => True) ∧
    ∀ x y, x ≠ y → H6 x = H6 y → (spongeState 6 x).drop 4 ≠ (spongeState 6 y).drop 4 := by
  have step (cs : List UInt64) (a : List UInt64) (ha : a.length = 25) :
      (cs.foldl kRound a).length = 25 ∧ ∀ b, b.length = 25 → cs.foldl kRound a = cs.foldl kRound b → a = b := by
    induction cs generalizing a with
    | nil => exact ⟨ha,fun _ _ h => h⟩
    | cons rc cs ih =>
      have l (s : List UInt64) : (kRound s rc).length = 25 := rfl
      have u := ih _ (l a)
      exact ⟨u.1,fun b hb e => round_inj ha hb rc (u.2 _ (l b) e)⟩
  have len (m : Msg 135) : (absorb m).length = 25 := rfl
  have sound (cs) : ¬ aliasAt cs := by
    rintro ⟨x,y,ne,h⟩; exact ne (input ((step cs _ (len x)).2 _ (len y) h))
  refine ⟨⟨fun cs _ => sound cs,fun _ _ => trivial,[1],trivial,by decide⟩,?_⟩
  intro x y ne h tail
  have head : (spongeState 6 x).take 4 = (spongeState 6 y).take 4 :=
    Encoding.sponge_take4_inj (spongeState_length 6 x) (spongeState_length 6 y) h
  apply sound (rcGenAux 6 1); refine ⟨x,y,ne,?_⟩
  change spongeState 6 x = spongeState 6 y
  rw [← List.take_append_drop 4 (spongeState 6 x), head, tail, List.take_append_drop]

#print axioms cover
end HashFrontier.D4

namespace HashFrontier.D5
open Spec Keccak

-- Six observable difference bits at one slice z of Row 0 across the final χ step:
--   0..4 : pre-χ input differences ΔB[0..4][z] (= ρ-rotated main diagonal of θ(A_k))
--   5    : post-χ unreturned Row-0 rate lane difference ΔA[(4,0)][z]
abbrev Row0Obs := Fin 6 → Option Bool
abbrev Row0Vec := Fin 6 → Bool

def accepts (r : Row0Obs) (v : Row0Vec) : Bool :=
  (List.finRange 6).all fun i => (r i).getD (v i) == v i

def chiBit (u : Fin 5 → Bool) (x : Fin 5) : Bool :=
  u x ^^ (!(u (x + 1)) && u (x + 2))

def chiRealizes (v : Row0Vec) : Prop :=
  ∃ u w : Fin 5 → Bool,
    (∀ i : Fin 4, chiBit u ⟨i.val, by omega⟩ = chiBit w ⟨i.val, by omega⟩) ∧
    (∀ i : Fin 5, v ⟨i.val, by omega⟩ = (u i ^^ w i)) ∧
    v 5 = (chiBit u 4 ^^ chiBit w 4)

-- Exact 6-node monotone poset:
--   0 ≤ 2 ≤ 4 = 5   and   1 ≤ 3 ≤ 4 = 5
def leq (i j : Fin 6) : Bool :=
  i == j ||
  (i == 0 && (j == 2 || j == 4 || j == 5)) ||
  (i == 1 && (j == 3 || j == 4 || j == 5)) ||
  (i == 2 && (j == 4 || j == 5)) ||
  (i == 3 && (j == 4 || j == 5)) ||
  (i == 4 && j == 5) ||
  (i == 5 && j == 4)

def monotone (v : Row0Vec) : Bool :=
  (List.finRange 6).all fun i => (List.finRange 6).all fun j =>
    !leq i j || !v i || v j

def bijValid (v : Row0Vec) : Bool :=
  ((List.finRange 5).any fun i => v ⟨i.val, by omega⟩) == v 5

def excluded (r : Row0Obs) : Prop :=
  ∃ i j : Fin 6, leq i j = true ∧ r i = some true ∧ r j = some false

-- Derived baseline from D4 + χ bijectivity alone (ΔB[0..4] = 0 ↔ ΔA[4] = 0).
def old (r : Row0Obs) : Prop :=
  ∀ v : Row0Vec, accepts r v = true → bijValid v = false

private theorem leq_refl : ∀ i : Fin 6, leq i i = true := by decide
private theorem leq_trans : ∀ i j k : Fin 6, leq i j = true → leq j k = true → leq i k = true := by decide

-- Exact 5-bit χ characterization via explicit 6-bit mask enumeration.
private def bnat (b : Bool) (w : Nat) : Nat := if b then w else 0
private def maskToVec (m : Fin 64) : Row0Vec := fun i => m.val.testBit i.val
private def vecToMask (v : Row0Vec) : Fin 64 :=
  ⟨bnat (v 0) 1 + bnat (v 1) 2 + bnat (v 2) 4 + bnat (v 3) 8 + bnat (v 4) 16 + bnat (v 5) 32,
   by cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases v 4 <;> cases v 5 <;> decide⟩

private theorem mask_vec_inv (v : Row0Vec) : maskToVec (vecToMask v) = v := by
  funext i
  have h : ∀ (a0 a1 a2 a3 a4 a5 : Bool) (i : Fin 6),
      (bnat a0 1 + bnat a1 2 + bnat a2 4 + bnat a3 8 + bnat a4 16 + bnat a5 32).testBit i.val =
      (match i.val with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5) := by decide
  have hval : (match i.val with | 0 => v 0 | 1 => v 1 | 2 => v 2 | 3 => v 3 | 4 => v 4 | _ => v 5) = v i := by
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _, hi⟩ <;> first | rfl | omega
  exact (h (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) i).trans hval

private def chiRow (u : Fin 32) : Fin 5 → Bool := fun i => u.val.testBit i.val
private def chiRealizesB (m : Fin 64) : Bool :=
  let v := maskToVec m
  (List.finRange 32).any fun u =>
    let bu := chiRow u
    let bw : Fin 5 → Bool := fun i => bu i ^^ v ⟨i.val, by omega⟩
    ((List.finRange 4).all fun i => chiBit bu ⟨i.val, by omega⟩ == chiBit bw ⟨i.val, by omega⟩) &&
    (v 5 == (chiBit bu 4 ^^ chiBit bw 4))

private theorem chi_iff_monotone_mask :
    ∀ m : Fin 64, chiRealizesB m = monotone (maskToVec m) := by decide

private theorem monotone_imp_bij_mask :
    ∀ m : Fin 64, monotone (maskToVec m) = true → bijValid (maskToVec m) = true := by decide

private theorem chiRealizes_iff_monotone (v : Row0Vec) :
    chiRealizes v ↔ monotone v = true := by
  have toU (u : Fin 5 → Bool) : ∃ n : Fin 32, chiRow n = u := by
    let n : Fin 32 :=
      ⟨bnat (u 0) 1 + bnat (u 1) 2 + bnat (u 2) 4 + bnat (u 3) 8 + bnat (u 4) 16,
       by cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;> cases u 4 <;> decide⟩
    refine ⟨n, funext fun i => ?_⟩
    have h : ∀ (a0 a1 a2 a3 a4 : Bool) (i : Fin 5),
        (bnat a0 1 + bnat a1 2 + bnat a2 4 + bnat a3 8 + bnat a4 16).testBit i.val =
        (match i.val with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4) := by decide
    have hval : (match i.val with | 0 => u 0 | 1 => u 1 | 2 => u 2 | 3 => u 3 | _ => u 4) = u i := by
      rcases i with ⟨_ | _ | _ | _ | _ | _, hi⟩ <;> first | rfl | omega
    exact (h (u 0) (u 1) (u 2) (u 3) (u 4) i).trans hval
  rw [← mask_vec_inv v, ← chi_iff_monotone_mask (vecToMask v)]
  generalize vecToMask v = m
  constructor
  · rintro ⟨u, w, hdig, hdx, ha4⟩
    obtain ⟨n, rfl⟩ := toU u
    unfold chiRealizesB
    rw [List.any_eq_true]
    refine ⟨n, List.mem_finRange n, ?_⟩
    have hw : (fun i : Fin 5 => chiRow n i ^^ maskToVec m ⟨i.val, by omega⟩) = w := by
      funext i; rw [hdx i]
      cases chiRow n i <;> cases w i <;> rfl
    rw [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    refine ⟨fun i _ => beq_iff_eq.mpr (by rw [hw]; exact hdig i), by rw [hw]; exact ha4⟩
  · intro h
    unfold chiRealizesB at h
    rw [List.any_eq_true] at h
    obtain ⟨n, _, hn⟩ := h
    rw [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hn
    refine ⟨chiRow n, fun i => chiRow n i ^^ maskToVec m ⟨i.val, by omega⟩, ?_, ?_, ?_⟩
    · intro i; exact beq_iff_eq.mp (hn.1 i (List.mem_finRange i))
    · intro i; dsimp only; cases chiRow n i <;> cases maskToVec m ⟨i.val, by omega⟩ <;> rfl
    · exact hn.2

private theorem exactPoset (r : Row0Obs) :
    ¬ excluded r ↔ ∃ v : Row0Vec, accepts r v = true ∧ chiRealizes v := by
  constructor
  · intro hok
    let v : Row0Vec := fun j => (List.finRange 6).any fun i => leq i j && (r i == some true)
    have hmon : monotone v = true := by
      unfold monotone
      rw [List.all_eq_true]; intro i _
      rw [List.all_eq_true]; intro j _
      by_cases hij : leq i j = true
      · by_cases hvi : v i = true
        · have hvj : v j = true := by
            unfold v at hvi ⊢
            rw [List.any_eq_true] at hvi ⊢
            obtain ⟨k, hk, hkb⟩ := hvi
            rw [Bool.and_eq_true] at hkb
            exact ⟨k, hk, (Bool.and_eq_true _ _).mpr ⟨leq_trans k i j hkb.1 hij, hkb.2⟩⟩
          simp [hij, hvi, hvj]
        · simp [hvi]
      · simp [hij]
    have hacc : accepts r v = true := by
      unfold accepts
      rw [List.all_eq_true]; intro j _
      cases hrj : r j with
      | none => simp
      | some b =>
        cases b with
        | true =>
          have hvj : v j = true := by
            unfold v; rw [List.any_eq_true]
            exact ⟨j, List.mem_finRange j, by simp [leq_refl j, hrj]⟩
          simp [hvj]
        | false =>
          have hvj : v j = false := by
            unfold v
            cases h : (List.finRange 6).any fun i => leq i j && (r i == some true)
            · rfl
            · rw [List.any_eq_true] at h
              obtain ⟨i, _, hi⟩ := h
              rw [Bool.and_eq_true, beq_iff_eq] at hi
              exact False.elim (hok ⟨i, j, hi.1, hi.2, hrj⟩)
          simp [hvj]
    exact ⟨v, hacc, (chiRealizes_iff_monotone v).mpr hmon⟩
  · rintro ⟨v, hacc, hchi⟩ ⟨i, j, hij, hri, hrj⟩
    have hmon := (chiRealizes_iff_monotone v).mp hchi
    unfold accepts at hacc; rw [List.all_eq_true] at hacc
    have hi := hacc i (List.mem_finRange i); rw [hri] at hi
    have hj := hacc j (List.mem_finRange j); rw [hrj] at hj
    have hvi : v i = true := (beq_iff_eq.mp hi).symm
    have hvj : v j = false := (beq_iff_eq.mp hj).symm
    unfold monotone at hmon; rw [List.all_eq_true] at hmon
    have hstep := hmon i (List.mem_finRange i); rw [List.all_eq_true] at hstep
    have hc := hstep j (List.mem_finRange j)
    simp [hij, hvi, hvj] at hc

-- Link rcGenAux (k + 1) to rcGenAux k ++ [lastRC] so spongeState (k + 1) = kRound (spongeState k) rc.
private theorem rcGenAux_succ_snoc (k r0 : Nat) :
    ∃ rc : UInt64, rcGenAux (k + 1) r0 = rcGenAux k r0 ++ [rc] := by
  induction k generalizing r0 with
  | zero =>
    unfold rcGenAux
    exact ⟨_, rfl⟩
  | succ k ih =>
    unfold rcGenAux
    obtain ⟨rc, hrc⟩ := ih (rcGenAux.build 7 r0 0).1
    exact ⟨rc, by simp [hrc]⟩

def row0Diff (k : Nat) (x y : Msg 135) (z : Fin 64) : Row0Vec :=
  let prevX := spongeState k x
  let prevY := spongeState k y
  let postX := spongeState (k + 1) x
  let postY := spongeState (k + 1) y
  fun i =>
    if h : i.val < 5 then
      bit (preChi prevX ⟨i.val, h⟩ 0) z ^^ bit (preChi prevY ⟨i.val, h⟩ 0) z
    else
      bit (lane postX 4 0) z ^^ bit (lane postY 4 0) z

private theorem row0_sound (k : Nat) (x y : Msg 135) (h : sponge (k + 1) x = sponge (k + 1) y)
    (z : Fin 64) : chiRealizes (row0Diff k x y z) := by
  obtain ⟨rc, hrc⟩ := rcGenAux_succ_snoc k 1
  have stepEq (m : Msg 135) : spongeState (k + 1) m = kRound (spongeState k m) rc := by
    unfold spongeState
    rw [hrc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have head : (spongeState (k + 1) x).take 4 = (spongeState (k + 1) y).take 4 :=
    Encoding.sponge_take4_inj (D4.spongeState_length (k + 1) x) (D4.spongeState_length (k + 1) y) h
  have laneEq (i : Fin 4) :
      lane (spongeState (k + 1) x) ⟨i.val, by omega⟩ 0 =
      lane (spongeState (k + 1) y) ⟨i.val, by omega⟩ 0 := by
    have hi := congrArg (·[i.val]?) head
    have lx := D4.spongeState_length (k + 1) x
    have ly := D4.spongeState_length (k + 1) y
    simp only [List.getElem?_take, i.isLt, ↓reduceIte,
      List.getElem?_eq_getElem (show i.val < (spongeState (k + 1) x).length by omega),
      List.getElem?_eq_getElem (show i.val < (spongeState (k + 1) y).length by omega),
      Option.some.injEq] at hi
    unfold lane
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i.val < (spongeState (k + 1) x).length by omega),
      List.getElem?_eq_getElem (show i.val < (spongeState (k + 1) y).length by omega),
      Option.getD_some, hi]
  have chiBitEq (a : List UInt64) (i : Fin 5) :
      bit (chi (fun j => preChi a j 0) i) z = chiBit (fun j => bit (preChi a j 0) z) i := by
    simp only [chi, chiBit, bit, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
      BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true z.isLt, Bool.true_and]
  refine ⟨fun i => bit (preChi (spongeState k x) i 0) z,
          fun i => bit (preChi (spongeState k y) i 0) z, ?_, ?_, ?_⟩
  · intro i
    have hl := congrArg (fun w => bit w z) (laneEq i)
    rw [stepEq x, stepEq y, link, link] at hl
    dsimp only at hl
    split at hl
    · simp only [bit, UInt64.toBitVec_xor, BitVec.getLsbD_xor] at hl
      have heq := (Bool.xor_left_inj (z := bit rc z)).mp hl
      change bit _ z = bit _ z at heq
      rwa [chiBitEq, chiBitEq] at heq
    · rwa [chiBitEq, chiBitEq] at hl
  · intro i
    simp [row0Diff, i.isLt]
  · have hx := congrArg (fun w => bit w z) (by rw [stepEq x, link] : lane (spongeState (k + 1) x) 4 0 = _)
    have hy := congrArg (fun w => bit w z) (by rw [stepEq y, link] : lane (spongeState (k + 1) y) 4 0 = _)
    dsimp only at hx hy
    have h4 : (4 : X) ≠ 0 := by decide
    simp only [h4, false_and, ↓reduceIte, chiBitEq] at hx hy
    have h5 : ¬ ((5 : Fin 6).val < 5) := by decide
    simp only [row0Diff, h5, ↓reduceDIte, hx, hy]

def observed (r : Row0Obs) : Prop :=
  ∃ (x y : Msg 135) (z : Fin 64), x ≠ y ∧ H6 x = H6 y ∧ accepts r (row0Diff 5 x y z) = true

/-- D5: exact final-round Row-0 χ poset on SHA3-256, rate-lane (4,0) forcing from θ(A_k),
    strict Gain over the D4 + χ-bijectivity baseline, and exact finite slice counts. -/
theorem cover :
    (∀ r : Row0Obs, ¬ excluded r ↔ ∃ v : Row0Vec, accepts r v = true ∧ chiRealizes v) ∧
    (∀ (k : Nat) (x y : Msg 135), sponge (k + 1) x = sponge (k + 1) y →
      ∀ (i : Fin 5) (z : Fin 64),
        bit (thetaDiag (spongeState k x) i) z ≠ bit (thetaDiag (spongeState k y) i) z →
        bit (lane (spongeState (k + 1) x) 4 0) (z + Fin.ofNat 64 (rhoK i i)) ≠
        bit (lane (spongeState (k + 1) y) 4 0) (z + Fin.ofNat 64 (rhoK i i))) ∧
    Gain observed old excluded ∧
    ((List.finRange 64).filter fun m => monotone (maskToVec m)).length = 10 ∧
    ((List.finRange 64).filter fun m => bijValid (maskToVec m)).length = 32 := by
  refine ⟨exactPoset, ?_, ⟨?_, ?_, ?_⟩, by decide, by decide⟩
  · intro k x y h i z hdiff
    let z' : Fin 64 := z + Fin.ofNat 64 (rhoK i i)
    have hmon := (chiRealizes_iff_monotone _).mp (row0_sound k x y h z')
    have hsub : z' - Fin.ofNat 64 (rhoK i i) = z := by
      apply Fin.ext; simp [z', Fin.val_add, Fin.val_sub]; omega
    have hpre (m : Msg 135) :
        bit (preChi (spongeState k m) i 0) z' = bit (thetaDiag (spongeState k m) i) z := by
      rw [preChi_row0, rot, hsub]
    have hbi : row0Diff k x y z' ⟨i.val, by omega⟩ = true := by
      simp only [row0Diff, i.isLt, ↓reduceDIte, hpre]
      cases h1 : bit (thetaDiag (spongeState k x) i) z <;>
        cases h2 : bit (thetaDiag (spongeState k y) i) z <;> simp_all
    have hle_all : ∀ j : Fin 5, leq ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ 5 = true := by decide
    have hle : leq ⟨i.val, by omega⟩ 5 = true := hle_all i
    unfold monotone at hmon; rw [List.all_eq_true] at hmon
    have hstep := hmon ⟨i.val, by omega⟩ (List.mem_finRange _)
    rw [List.all_eq_true] at hstep
    have hc := hstep 5 (List.mem_finRange 5)
    simp only [hle, hbi, Bool.not_true, Bool.false_or] at hc
    have h5 : ¬ ((5 : Fin 6).val < 5) := by decide
    simp only [row0Diff, h5, ↓reduceDIte] at hc
    intro heq; rw [heq, Bool.xor_self] at hc; exact Bool.false_ne_true hc
  · rintro r hex ⟨x, y, z, _, h6, hacc⟩
    exact (exactPoset r).mpr ⟨row0Diff 5 x y z, hacc, row0_sound 5 x y h6 z⟩ hex
  · intro r hold
    by_cases hex : excluded r
    · exact hex
    · obtain ⟨v, hacc, hchi⟩ := (exactPoset r).mp hex
      have hmon := (chiRealizes_iff_monotone v).mp hchi
      have hbij : bijValid v = true := by
        rw [← mask_vec_inv v] at hmon ⊢
        exact monotone_imp_bij_mask (vecToMask v) hmon
      exact False.elim (Bool.false_ne_true ((hold v hacc).symm.trans hbij))
  · -- Separating witness where ΔB[4] = ΔA[4] = 1 already holds (beyond naive L4=1!):
    let r : Row0Obs := fun i =>
      match i.val with
      | 0 => some true
      | 2 => some false
      | 4 => some true
      | 5 => some true
      | _ => none
    refine ⟨r, ⟨0, 2, by decide, rfl, rfl⟩, ?_⟩
    intro hold
    let v : Row0Vec := fun i => i == 0 || i == 4 || i == 5
    have hacc : accepts r v = true := by decide
    have hbij : bijValid v = true := by decide
    exact Bool.false_ne_true ((hold v hacc).symm.trans hbij)

#print axioms cover
end HashFrontier.D5
