import Spec
namespace HashFrontier.D1
open Sha2 Spec

/-- Three full-state observations determine a schedule, at any offset. -/
theorem unique {w : Nat} {σ₀ σ₁ : BitVec w → BitVec w} {W V : Nat → BitVec w}
    {f g} {iv : Sha2State w} (hw : IsSha2Schedule σ₀ σ₁ W) (hv : IsSha2Schedule σ₀ σ₁ V)
    (s : Nat) (a : sha2Run f g iv W s = sha2Run f g iv V s)
    (b : sha2Run f g iv W (s+8) = sha2Run f g iv V (s+8))
    (c : sha2Run f g iv W (s+16) = sha2Run f g iv V (s+16)) : W = V := by
  have segment (t : Nat) (l : sha2Run f g iv W t = sha2Run f g iv V t)
      (r : sha2Run f g iv W (t+8) = sha2Run f g iv V (t+8)) :
      ∀ j, j < 8 → W (t+j) = V (t+j) := by
    have shift (U : Nat → BitVec w) (n : Nat) :
        sha2Run f g iv U (t+n) = sha2Run (fun i => f (t+i)) g (sha2Run f g iv U t) (fun i => U (t+i)) n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        conv => rhs; rw [sha2Run, ← ih]
        rfl
    rw [shift W 8, shift V 8, l] at r
    exact sha2_all_width_no_lc_le_8 _ _ _ _ _ 8 (by decide) r
  have window : ∀ j, j < 16 → W (s+j) = V (s+j) := by
    intro j hj
    by_cases h : j < 8
    · exact segment s a b j h
    · rw [show s+j = s+8+(j-8) by omega]
      exact segment (s+8) b c (j-8) (by omega)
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
    apply ne
    funext j
    have hj := congrFun he j.val
    simpa only [words, sha2Sched, j.isLt, ↓reduceDIte, Nat.mod_eq_of_lt j.isLt] using hj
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
