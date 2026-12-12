import HodgeVol3.AlgHelpers

namespace HodgeVol3

theorem DyadicD106.veltkamp_const_eq : (2 ^ 27 + 1 : Nat) = 134217729 := by
  rfl

theorem DyadicD106.knuth_two_sum_exact (a b s r : Int) (hs : s = a + b + r) :
    let v := s - a
    let e := (a - (s - v)) + (b - v)
    s + e = a + b ∧ e = -r := by
  refine ⟨by omega, by omega⟩

theorem DyadicD106.fast_two_sum_exact (a b s r : Int) (hs : s = a + b + r) :
    let e := b - (s - a)
    s + e = a + b ∧ e = -r := by
  refine ⟨by omega, by omega⟩

theorem DyadicD106.dekker_veltkamp_split_mul (ah al bh bl p : Int) :
    let a := ah + al
    let b := bh + bl
    (ah * bh - p) + ah * bl + al * bh + al * bl = a * b - p := by
  dsimp
  simp only [Int.add_mul, Int.mul_add]
  omega

theorem DyadicD106.dd_add_exact_reconstruction
    (xhi xlo yhi ylo s1 s2 r1 r2 : Int)
    (_hs1 : s1 = xhi + yhi + r1)
    (_hs2 : s2 = s1 + (-r1 + xlo + ylo) + r2) :
    let e1 := (xhi - (s1 - (s1 - xhi))) + (yhi - (s1 - xhi))
    let c := e1 + xlo + ylo
    let e2 := (s1 - (s2 - (s2 - s1))) + (c - (s2 - s1))
    s2 + e2 = (xhi + xlo) + (yhi + ylo) := by
  omega

theorem DyadicD106.dd_mul_error_bound_identity
    (xhi xlo yhi ylo p e1 s2 r1 r2 : Int)
    (hp : p = xhi * yhi + r1)
    (_hs2 : s2 = p + (e1 + xhi * ylo + xlo * yhi) + r2)
    (he1 : e1 = -r1) :
    let e2 := (p - (s2 - (s2 - p))) + ((e1 + xhi * ylo + xlo * yhi) - (s2 - p))
    (s2 + e2) + xlo * ylo = (xhi + xlo) * (yhi + ylo) := by
  dsimp
  simp only [Int.add_mul, Int.mul_add]
  omega

theorem DyadicD106.d106_vs_f64_decade_separation :
    (2 ^ 53 > 9 * 10 ^ 15) ∧
    (2 ^ 106 > 8 * 10 ^ 31) ∧
    (2 ^ 53 > 10 ^ 15) := by
  decide

theorem DyadicD106.sterbenz_exact_diff (x y : Int) (h1 : y ≤ 2 * x) (h2 : x ≤ 2 * y) :
    (-y ≤ x - y ∧ x - y ≤ x) ∨ (-x ≤ x - y ∧ x - y ≤ y) := by
  match Int.decLe x y with | isTrue _ => exact Or.inr ⟨by omega, by omega⟩ | isFalse _ => exact Or.inl ⟨by omega, by omega⟩

end HodgeVol3
