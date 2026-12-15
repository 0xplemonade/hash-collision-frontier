import Spec

namespace HashFrontier.Encoding
open Spec

theorem be_foldl_inj {xs ys : List UInt8} (len : xs.length = ys.length) (a b : Nat)
    (h : xs.foldl (fun n x => n * 256 + x.toNat) a = ys.foldl (fun n x => n * 256 + x.toNat) b) :
    a = b ∧ xs = ys := by
  induction xs generalizing ys a b with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨e, t⟩ := ih (Nat.succ.inj len) (a * 256 + x.toNat) (b * 256 + y.toNat) h
      have := x.toNat_lt
      have := y.toNat_lt
      have xy : x = y := UInt8.toNat_inj.mp (by omega)
      exact ⟨by omega, by rw [xy, t]⟩

theorem be_inj {xs ys : List UInt8} (len : xs.length = ys.length) (h : be xs = be ys) : xs = ys :=
  (be_foldl_inj len 0 0 h).2

theorem be_lt (xs : List UInt8) : be xs < 256 ^ xs.length := by
  have aux (l : List UInt8) (a : Nat) :
      l.foldl (fun n x => n * 256 + x.toNat) a < (a + 1) * 256 ^ l.length := by
    induction l generalizing a with
    | nil => simp
    | cons x l ih =>
      have hx := x.toNat_lt
      have step := ih (a * 256 + x.toNat)
      simp only [List.foldl_cons, List.length_cons, Nat.pow_succ] at *
      have hle : a * 256 + x.toNat + 1 ≤ (a + 1) * 256 := by omega
      have hmul : (a * 256 + x.toNat + 1) * 256 ^ l.length ≤ ((a + 1) * 256) * 256 ^ l.length :=
        Nat.mul_le_mul_right _ hle
      have hre : (a + 1) * (256 ^ l.length * 256) = ((a + 1) * 256) * 256 ^ l.length := by
        rw [Nat.mul_comm (256 ^ l.length) 256, Nat.mul_assoc]
      omega
  simpa [be] using aux xs 0

theorem le_length (n v : Nat) : (le n v).length = n := by
  simp [le]

private theorem le_succ (n v : Nat) : le (n + 1) v = UInt8.ofNat v :: le n (v / 256) := by
  unfold le
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq]
  refine ⟨by simp, ?_⟩
  apply List.map_congr_left
  intro i _
  change UInt8.ofNat (v >>> (8 * (i + 1))) = UInt8.ofNat ((v / 256) >>> (8 * i))
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  congr 2
  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]

/-- Width-parametric injectivity of little-endian byte serialization `le n`. -/
theorem le_inj {n u v : Nat} (hu : u < 256 ^ n) (hv : v < 256 ^ n) (h : le n u = le n v) :
    u = v := by
  induction n generalizing u v with
  | zero =>
    simp at hu hv
    omega
  | succ n ih =>
    rw [le_succ, le_succ] at h
    obtain ⟨hd, tl⟩ := List.cons.inj h
    have hm : u % 256 = v % 256 := by
      have e := congrArg UInt8.toNat hd
      simpa [UInt8.toNat_ofNat'] using e
    have hu' : u / 256 < 256 ^ n := by
      rw [Nat.pow_succ] at hu
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hv' : v / 256 < 256 ^ n := by
      rw [Nat.pow_succ] at hv
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hq : u / 256 = v / 256 := ih hu' hv' tl
    omega

/-- Width-parametric injectivity of fixed-width little-endian word lists packed by `be`. -/
theorem flatMap_le_inj {α : Type} {n : Nat} {f : α → Nat}
    (hb : ∀ x, f x < 256 ^ n) (hi : ∀ x y, f x = f y → x = y)
    {xs ys : List α} (len : xs.length = ys.length)
    (h : be (xs.flatMap fun x => le n (f x)) = be (ys.flatMap fun x => le n (f x))) :
    xs = ys := by
  have flatLen (zs : List α) : (zs.flatMap fun x => le n (f x)).length = zs.length * n := by
    induction zs with
    | nil => simp
    | cons z zs ih =>
      simp [List.flatMap_cons, le_length, ih, Nat.succ_mul, Nat.add_comm]
  have bytesEq := be_inj (by rw [flatLen, flatLen, len]) h
  clear h flatLen
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.flatMap_cons] at bytesEq
      obtain ⟨w, t⟩ := List.append_inj bytesEq (by rw [le_length, le_length])
      rw [hi x y (le_inj (hb x) (hb y) w), ih (Nat.succ.inj len) t]

theorem load_le_u64_inj {s t : List UInt8} (ls : s.length = 8) (lt : t.length = 8)
    (h : UInt64.ofNat (be s.reverse) = UInt64.ofNat (be t.reverse)) : s = t := by
  have hs : be s.reverse < 2 ^ 64 := by
    have := be_lt s.reverse
    rw [List.length_reverse, ls] at this
    exact this
  have ht : be t.reverse < 2 ^ 64 := by
    have := be_lt t.reverse
    rw [List.length_reverse, lt] at this
    exact this
  have e := congrArg UInt64.toNat h
  rw [UInt64.toNat_ofNat_of_lt' hs, UInt64.toNat_ofNat_of_lt' ht] at e
  exact List.reverse_inj.mp (be_inj (by simp [ls, lt]) e)

theorem wire_inj {f g : Fin 8 → UInt32} (h : wire f = wire g) : f = g := by
  have eqL : List.ofFn f = List.ofFn g :=
    flatMap_le_inj (n := 4) (f := UInt32.toNat) (fun x => x.toNat_lt)
      (fun _ _ e => UInt32.toNat_inj.mp e) (by simp) h
  funext i
  have := congrArg (·[i.val]?) eqL
  simpa only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] using this

theorem sponge_take4_inj {a b : List UInt64} (la : a.length = 25) (lb : b.length = 25)
    (h : be ((a.take 4).flatMap fun x => le 8 x.toNat) =
         be ((b.take 4).flatMap fun x => le 8 x.toNat)) :
    a.take 4 = b.take 4 :=
  flatMap_le_inj (n := 8) (f := UInt64.toNat) (fun x => x.toNat_lt)
    (fun _ _ e => UInt64.toNat_inj.mp e) (by simp [la, lb]) h

end HashFrontier.Encoding
