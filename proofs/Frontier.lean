import Spec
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
