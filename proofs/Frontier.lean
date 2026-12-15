import Spec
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

-- Check the wire encoding rather than assuming digest equality gives word equality.
private theorem bytes {xs ys : List UInt8} (len : xs.length = ys.length) (a b : Nat)
    (h : xs.foldl (fun n x => n*256+x.toNat) a = ys.foldl (fun n x => n*256+x.toNat) b) :
    a = b ∧ xs = ys := by
  induction xs generalizing ys a b with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨e,t⟩ := ih (Nat.succ.inj len) (a*256+x.toNat) (b*256+y.toNat) h
      have := x.toNat_lt; have := y.toNat_lt
      have xy : x = y := UInt8.toNat_inj.mp (by omega)
      exact ⟨by omega, by rw [xy,t]⟩

private theorem word {x y : UInt32} (h : le 4 x.toNat = le 4 y.toNat) : x = y := by
  change [UInt8.ofNat x.toNat, UInt8.ofNat (x.toNat >>> 8), UInt8.ofNat (x.toNat >>> 16), UInt8.ofNat (x.toNat >>> 24)] =
    [UInt8.ofNat y.toNat, UInt8.ofNat (y.toNat >>> 8), UInt8.ofNat (y.toNat >>> 16), UInt8.ofNat (y.toNat >>> 24)] at h
  simp only [List.cons.injEq, ← UInt8.toNat_inj, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow] at h
  have := x.toNat_lt; have := y.toNat_lt
  apply UInt32.toNat_inj.mp; omega

private theorem wireEq {f g : Fin 8 → UInt32} (h : wire f = wire g) : f = g := by
  let emit (x : UInt32) := le 4 x.toNat
  have decode {n} (x y : Fin n → UInt32)
      (e : (List.ofFn x).flatMap emit = (List.ofFn y).flatMap emit) : x = y := by
    induction n with
    | zero => exact funext fun i => Fin.elim0 i
    | succ n ih =>
      simp only [List.ofFn_succ, List.flatMap_cons] at e
      obtain ⟨a,b⟩ := List.append_inj e (by simp [emit,le])
      funext i; cases i using Fin.cases with
      | zero => exact word a
      | succ i => exact congrFun (ih _ _ b) i
  apply decode
  exact (bytes (by simp [le]) 0 0 h).2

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
    · intro h; funext i; apply (bit i).mp; rw [wireEq h]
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

private theorem load {s t : List UInt8} (ls : s.length = 8) (lt : t.length = 8)
    (h : UInt64.ofNat (be s.reverse) = UInt64.ofNat (be t.reverse)) : s = t := by
  have bound (a : List UInt8) : be a.reverse < 256^a.length := by
    induction a with
    | nil => decide
    | cons b l ih =>
      have := b.toNat_lt
      simp only [be,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,
        List.length_cons,Nat.pow_succ] at *
      omega
  have u := bound s; have v := bound t
  rw [ls] at u; rw [lt] at v
  have e := congrArg UInt64.toNat h
  rw [UInt64.toNat_ofNat_of_lt' u, UInt64.toNat_ofNat_of_lt' v] at e
  exact List.reverse_inj.mp (D3.bytes (by simp [ls,lt]) 0 0 e).2

private theorem input {x y : Msg 135} (h : absorb x = absorb y) : x = y := by
  have words := List.map_inj_left.mp (List.append_cancel_right h)
  have e : spongePad x = spongePad y := by
    apply List.ext_getElem?; intro i
    by_cases hi : i < 136
    · have w := load (by simp [size]; omega) (by simp [size]; omega)
        (words (i/8) (List.mem_range.mpr (by omega)))
      have u := congrArg (·[i%8]?) w
      simpa only [List.getElem?_take,ite_eq_left (Nat.mod_lt i (by decide : 0 < 8)),
        List.getElem?_drop,show 8*(i/8)+i%8 = i by omega] using u
    · simp [List.getElem?_eq_none (show (spongePad x).length ≤ i by rw [size]; omega),
        List.getElem?_eq_none (show (spongePad y).length ≤ i by rw [size]; omega)]
  exact Subtype.ext (List.append_inj_left e (Nat.le_antisymm
    (Nat.le_of_not_gt fun k => shorter k e.symm) (Nat.le_of_not_gt fun k => shorter k e)))

private theorem emit {a b : List UInt64} (len : a.length = b.length)
    (h : a.flatMap (fun x => le 8 x.toNat) = b.flatMap (fun x => le 8 x.toNat)) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      simp only [List.flatMap_cons] at h
      obtain ⟨w,t⟩ := List.append_inj h (by simp [le])
      rw [ih (Nat.succ.inj len) t]; congr 1
      simp only [le,List.range_succ,List.range_zero,List.map_cons,List.map_nil,
        List.cons_append,List.nil_append,List.cons.injEq,← UInt8.toNat_inj,
        UInt8.toNat_ofNat',Nat.shiftRight_eq_div_pow] at w
      have := x.toNat_lt; have := y.toNat_lt
      apply UInt64.toNat_inj.mp; omega

def aliasAt (cs : List UInt64) := ∃ x y, x ≠ y ∧ cs.foldl kRound (absorb x) = cs.foldl kRound (absorb y)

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
  have n (m : Msg 135) : (spongeState 6 m).length = 25 := (step _ _ (len m)).1
  have head : (spongeState 6 x).take 4 = (spongeState 6 y).take 4 := by
    apply emit (by simp [n]); exact (D3.bytes (by simp [le,n,List.map_const']) 0 0 h).2
  apply sound (rcGenAux 6 1); refine ⟨x,y,ne,?_⟩
  change spongeState 6 x = spongeState 6 y
  rw [← List.take_append_drop 4 (spongeState 6 x), head, tail, List.take_append_drop]

#print axioms cover
end HashFrontier.D4
