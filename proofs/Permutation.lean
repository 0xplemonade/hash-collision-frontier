import Keccak

namespace HashFrontier.Keccak
abbrev X := Fin 5
abbrev Z := Fin 64
abbrev State := List UInt64
def bit (a : UInt64) (z : Z) := a.toBitVec.getLsbD z
def lane (a : State) (x y : X) := a.getD (x.val + 5*y.val) 0
private def col (a : State) (x : X) :=
  lane a x 0 ^^^ lane a x 1 ^^^ lane a x 2 ^^^ lane a x 3 ^^^ lane a x 4
def mask (a : State) (x : X) := col a (x-1) ^^^ rol64k (col a (x+1)) 1
def preChi (a : State) (x y : X) :=
  let u := x + 3*y
  rol64k (lane a u x ^^^ mask a u) (rhoK u x)
def thetaDiag (a : State) (x : X) := lane a x x ^^^ mask a x
def chi (f : X → UInt64) (x : X) := f x ^^^ (~~~f (x+1) &&& f (x+2))

theorem preChi_row0 (a : State) (x : X) :
    preChi a x 0 = rol64k (thetaDiag a x) (rhoK x x) := by
  simp [preChi, thetaDiag]

-- Check this coordinate view against all 25 positions of the actual list round.
set_option maxHeartbeats 2000000 in
theorem link (a : State) (rc : UInt64) : ∀ x y : X,
    lane (kRound a rc) x y =
      let v := chi (fun i => preChi a i y) x
      if x = 0 ∧ y = 0 then v ^^^ rc else v := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  repeat' first | constructor | rfl

theorem rot (a : UInt64) (n : Nat) (z : Z) :
    bit (rol64k a n) z = bit a (z - Fin.ofNat 64 n) := by
  have h : (rol64k a n).toBitVec = a.toBitVec.rotateLeft n := by
    simp only [rol64k, beq_iff_eq, BitVec.rotateLeft, BitVec.rotateLeftAux]
    split
    · rename_i h; simp [h, BitVec.ushiftRight_eq_zero (show 64 ≤ 64 by decide)]
    · simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
        BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_umod, UInt64.toBitVec_sub, BitVec.toNat_sub]
      simp
      congr 2 <;> omega
  simp only [bit,h,BitVec.getLsbD_rotateLeft, Fin.val_sub, Fin.val_ofNat, decide_eq_true z.isLt, Bool.true_and]
  split <;> congr 1 <;> omega

private theorem ext64 {a c : UInt64} (h : ∀ z, bit a z = bit c z) : a = c :=
  UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => h ⟨i,hi⟩)

private theorem bx (a c : UInt64) (z : Z) : bit (a ^^^ c) z = (bit a z ^^ bit c z) := by
  simp [bit]

-- Squaring the parity recurrence doubles both offsets; the cross terms cancel.
private def recurs (p : X → Z → Bool) (d : X) (s : Z) :=
  ∀ x z, p x z = (p (x-d) z ^^ p (x+d) (z-s))
private theorem twice {p d s} (h : recurs p d s) : recurs p (d+d) (s+s) := by
  intro x z
  rw [h x z, h (x-d) z, h (x+d) (z-s)]
  have f : ∀ i j : X, i-j+j = i ∧ i+j-j = i ∧ i-j-j = i-(j+j) ∧ i+j+j = i+(j+j) := by decide
  have g : z-s-s = z-(s+s) := by apply Fin.ext; simp [Fin.val_sub, Fin.val_add]; omega
  obtain ⟨a,c,e,k⟩ := f x d
  rw [a,c,e,k,g, Bool.xor_assoc, ← Bool.xor_assoc (p x (z-s)), Bool.xor_self, Bool.false_xor]

private theorem zero {p} (h : recurs p 1 1) (x : X) (z : Z) : p x z = false := by
  have t : recurs p 4 0 := twice (twice (twice (twice (twice (twice h)))))
  have u (i : X) := t i z
  simp only [show z - 0 = z from (by apply Fin.ext; simp [Fin.val_sub])] at u
  have stop : ∀ a b c d e : Bool, a = (b ^^ e) → b = (c ^^ a) → c = (d ^^ b) →
      d = (e ^^ c) → e = (a ^^ d) → a = false ∧ b = false ∧ c = false ∧ d = false ∧ e = false := by decide
  have all := stop (p 0 z) (p 1 z) (p 2 z) (p 3 z) (p 4 z)
    (u 0) (u 1) (u 2) (u 3) (u 4)
  revert x; simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]; exact all

private def undo (f : X → UInt64) (x : X) :=
  f x ^^^ (~~~f (x+1) &&& (f (x+2) ^^^ (~~~f (x+3) &&& f (x+4))))
private theorem row (f : X → UInt64) (x : X) : undo (chi f) x = f x := by
  have law : ∀ a b c d e : Bool,
    ((a ^^ (!b && c)) ^^ (!(b ^^ (!c && d)) && ((c ^^ (!d && e)) ^^
      (!(d ^^ (!e && a)) && (e ^^ (!a && b)))))) = a := by decide
  apply ext64; intro z
  have each (i : X) := law (bit (f i) z) (bit (f (i+1)) z) (bit (f (i+2)) z)
    (bit (f (i+3)) z) (bit (f (i+4)) z)
  simp only [undo,chi,bit,UInt64.toBitVec_xor,UInt64.toBitVec_and,UInt64.toBitVec_not,
    BitVec.getLsbD_not,BitVec.getLsbD_and,BitVec.getLsbD_xor,decide_eq_true z.isLt,Bool.true_and]
  revert x; simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  exact ⟨each 0,each 1,each 2,each 3,each 4⟩

theorem round_inj {a c : State} (la : a.length = 25) (lc : c.length = 25) (rc : UInt64)
    (h : kRound a rc = kRound c rc) : a = c := by
  have eq (y : X) : chi (fun i => preChi a i y) = chi (fun i => preChi c i y) := by
    funext x
    have e := congrArg (fun l => lane l x y) h
    rw [link,link] at e
    split at e
    · apply ext64; intro z; apply Bool.xor_left_inj (z := bit rc z) |>.mp
      rw [← bx, ← bx,e]
    · exact e
  have theta (x y : X) : lane a x y ^^^ mask a x = lane c x y ^^^ mask c x := by
    let j := (x-y)*2
    have e := congrArg (fun f => undo f y) (eq j)
    rw [row,row] at e
    simp only [preChi, show y+3*j = x from (by
      exact (show ∀ x y : X, y+3*((x-y)*2) = x by decide) x y)] at e
    apply ext64; intro z
    have k (r : Z) : z+r-r = z := by apply Fin.ext; simp [Fin.val_add,Fin.val_sub]; omega
    have u := congrArg (fun w => bit w (z + Fin.ofNat 64 (rhoK x y))) e
    simpa only [rot,k] using u
  let p := fun x z => bit (col a x) z ^^ bit (col c x) z
  have hp : recurs p 1 1 := by
    intro x z
    have swap : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
    have dif (y : X) : (bit (lane a x y) z ^^ bit (lane c x y) z) = (bit (mask a x) z ^^ bit (mask c x) z) := by
      have e := congrArg (fun w => bit w z) (theta x y)
      simp only [bx] at e
      exact (show ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d) by decide) _ _ _ _ e
    change (bit (col a x) z ^^ bit (col c x) z) = _
    unfold col; simp only [bx]
    rw [swap, swap _ (bit (lane a x 3) z), swap _ (bit (lane a x 2) z), swap _ (bit (lane a x 1) z)]
    simp only [dif,Bool.xor_self,Bool.false_xor]
    simp only [mask,bx,rot]; rw [swap]; rfl
  have same (x : X) : col a x = col c x := by
    apply ext64; intro z; apply Bool.xor_left_inj (z := bit (col c x) z) |>.mp
    rw [Bool.xor_self]; exact zero hp x z
  apply List.ext_getElem (la.trans lc.symm); intro i hi hj
  have e := theta ⟨i%5,by omega⟩ ⟨i/5,by omega⟩
  simp only [mask,same,lane,show i%5+5*(i/5)=i by omega,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] at e
  apply ext64; intro z; have u := congrArg (fun w => bit w z) e
  simpa only [bx,Bool.xor_left_inj] using u
end HashFrontier.Keccak
