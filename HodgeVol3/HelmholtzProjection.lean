import HodgeVol3.CubicalTorus3D

namespace HodgeVol3

-- Blueprint Theorem 5 (Exact Published Signature)
theorem HelmholtzProjection.plaquette_curl_invariance_under_gradient
    (bx0 by1 bx1 by0 p00 p10 p11 p01 : Int) :
    ((bx0 - (p10 - p00)) + (by1 - (p11 - p10)) -
      (bx1 - (p11 - p01)) - (by0 - (p01 - p00))) =
    (bx0 + by1 - bx1 - by0) := by
  omega

theorem HelmholtzProjection.arbitrary_grid_curl_invariance
    (n : Nat) (vx vy vz phi : Nat → Nat → Nat → Int) (x y z : Nat) :
    (t3CurlX n (fun a b c => vx a b c - t3GradX n phi a b c)
               (fun a b c => vy a b c - t3GradY n phi a b c)
               (fun a b c => vz a b c - t3GradZ n phi a b c) x y z =
     t3CurlX n vx vy vz x y z) ∧
    (t3CurlY n (fun a b c => vx a b c - t3GradX n phi a b c)
               (fun a b c => vy a b c - t3GradY n phi a b c)
               (fun a b c => vz a b c - t3GradZ n phi a b c) x y z =
     t3CurlY n vx vy vz x y z) ∧
    (t3CurlZ n (fun a b c => vx a b c - t3GradX n phi a b c)
               (fun a b c => vy a b c - t3GradY n phi a b c)
               (fun a b c => vz a b c - t3GradZ n phi a b c) x y z =
     t3CurlZ n vx vy vz x y z) := by
  dsimp [t3CurlX, t3CurlY, t3CurlZ, t3GradX, t3GradY, t3GradZ]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem natBeqRefl : ∀ (n : Nat), (n == n) = true
  | 0 => rfl
  | k + 1 => natBeqRefl k

theorem natBeqTrueEq : ∀ (a b : Nat), (a == b) = true → a = b
  | 0, 0, _ => rfl
  | a + 1, b + 1, h => congrArg Nat.succ (natBeqTrueEq a b h)

def sumVertRange (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumVertRange f n + f n

def edgeDotGrad (phi : Nat → Int) : List (Int × Nat × Nat) → Int
  | [] => 0
  | (b, u, v) :: es => b * (phi v - phi u) + edgeDotGrad phi es

def divAt (w : Nat) : List (Int × Nat × Nat) → Int
  | [] => 0
  | (b, u, v) :: es => (if v == w then b else 0) - (if u == w then b else 0) + divAt w es

def allEdgeBounds (nV : Nat) : List (Int × Nat × Nat) → Prop
  | [] => True
  | (_, u, v) :: es => u < nV ∧ v < nV ∧ allEdgeBounds nV es

theorem HelmholtzProjection.sumVertRange_add (f g : Nat → Int) (n : Nat) :
    sumVertRange (fun w => f w + g w) n = sumVertRange f n + sumVertRange g n := by
  induction n with
  | zero => rfl
  | succ k ih => dsimp [sumVertRange]; omega

theorem HelmholtzProjection.sumVertRange_ite_miss
    (b : Int) (target : Nat) (phi : Nat → Int) (n : Nat) (hn : n ≤ target) :
    sumVertRange (fun w => (if target == w then b else 0) * phi w) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      dsimp [sumVertRange]
      have hk := ih (by omega)
      cases h : (target == k)
      · dsimp; omega
      · have heq := natBeqTrueEq target k h
        omega

theorem HelmholtzProjection.sumRange_ite_hit
    (b : Int) (target : Nat) (phi : Nat → Int) (n : Nat) (ht : target < n) :
    sumVertRange (fun w => (if target == w then b else 0) * phi w) n = b * phi target := by
  induction n with
  | zero => omega
  | succ k ih =>
      dsimp [sumVertRange]
      have hcmp : target < k ∨ target = k := by omega
      cases hcmp with
      | inl hk =>
          have hih := ih hk
          cases h : (target == k)
          · dsimp; omega
          · have heq := natBeqTrueEq target k h
            omega
      | inr heq =>
          subst heq
          have hm := HelmholtzProjection.sumVertRange_ite_miss b target phi target (by omega)
          rw [natBeqRefl target]
          dsimp
          omega

theorem HelmholtzProjection.sumVertRange_div_step (b : Int) (u v : Nat) (divR phi : Nat → Int) (m : Nat) :
    sumVertRange (fun w => ((if v == w then b else 0) - (if u == w then b else 0) + divR w) * phi w) m =
    sumVertRange (fun w => (if v == w then b else 0) * phi w) m - sumVertRange (fun w => (if u == w then b else 0) * phi w) m + sumVertRange (fun w => divR w * phi w) m := by
  induction m with
  | zero => rfl
  | succ k ihs => dsimp [sumVertRange]; rw [ihs]; simp only [Int.add_mul, Int.sub_mul]; omega

theorem HelmholtzProjection.discrete_divergence_grad_adjoint
    (nV : Nat) (phi : Nat → Int) (es : List (Int × Nat × Nat))
    (hbounds : allEdgeBounds nV es) :
    edgeDotGrad phi es = sumVertRange (fun w => divAt w es * phi w) nV := by
  induction es with
  | nil =>
      dsimp [edgeDotGrad, divAt]
      clear hbounds
      induction nV with
      | zero => rfl
      | succ k ih => dsimp [sumVertRange]; omega
  | cons e rest ih =>
      rcases e with ⟨b, u, v⟩
      rcases hbounds with ⟨hu_bnd, hv_bnd, hrest⟩
      have hih := ih hrest
      dsimp [edgeDotGrad, divAt]
      have hv := HelmholtzProjection.sumRange_ite_hit b v phi nV hv_bnd
      have hu := HelmholtzProjection.sumRange_ite_hit b u phi nV hu_bnd
      have hsplit := HelmholtzProjection.sumVertRange_div_step b u v (fun w => divAt w rest) phi nV
      rw [hsplit, hv, hu, <- hih, Int.mul_sub]

def sumSqSum : List (Int × Int) → Int
  | [] => 0
  | (c, g) :: rest => (c + g) * (c + g) + sumSqSum rest

def sumSqFst : List (Int × Int) → Int
  | [] => 0
  | (c, _) :: rest => c * c + sumSqFst rest

def sumSqSnd : List (Int × Int) → Int
  | [] => 0
  | (_, g) :: rest => g * g + sumSqSnd rest

def dotPairs : List (Int × Int) → Int
  | [] => 0
  | (c, g) :: rest => c * g + dotPairs rest

theorem HelmholtzProjection.l2_expansion (pairs : List (Int × Int)) :
    sumSqSum pairs = sumSqFst pairs + 2 * dotPairs pairs + sumSqSnd pairs := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨c, g⟩
      dsimp [sumSqSum, sumSqFst, sumSqSnd, dotPairs]
      have hsq : (c + g) * (c + g) = c * c + 2 * (c * g) + g * g := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have hgc : g * c = c * g := Int.mul_comm g c
        omega
      omega

theorem HelmholtzProjection.discrete_l2_pythagoras (pairs : List (Int × Int))
    (h_orth : dotPairs pairs = 0) :
    sumSqSum pairs = sumSqFst pairs + sumSqSnd pairs := by
  have hexp := HelmholtzProjection.l2_expansion pairs
  omega

def cleanGradPairs (phi : Nat → Int) : List (Int × Nat × Nat) → List (Int × Int)
  | [] => []
  | (b, u, v) :: es => (b, phi v - phi u) :: cleanGradPairs phi es

theorem HelmholtzProjection.dotPairs_cleanGrad_eq_edgeDotGrad
    (phi : Nat → Int) (es : List (Int × Nat × Nat)) :
    dotPairs (cleanGradPairs phi es) = edgeDotGrad phi es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨b, u, v⟩
      dsimp [cleanGradPairs, dotPairs, edgeDotGrad]
      omega

theorem HelmholtzProjection.discrete_l2_pythagoras_from_div_zero
    (nV : Nat) (phi : Nat → Int) (cleanEs : List (Int × Nat × Nat))
    (hbounds : allEdgeBounds nV cleanEs)
    (hdiv0 : ∀ w, w < nV → divAt w cleanEs = 0) :
    let pairs := cleanGradPairs phi cleanEs
    sumSqSum pairs = sumSqFst pairs + sumSqSnd pairs := by
  have hadj := HelmholtzProjection.discrete_divergence_grad_adjoint nV phi cleanEs hbounds
  have hzero : sumVertRange (fun w => divAt w cleanEs * phi w) nV = 0 := by
    clear hadj hbounds
    have hsub : ∀ k, k ≤ nV → sumVertRange (fun w => divAt w cleanEs * phi w) k = 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ m ih =>
          dsimp [sumVertRange]
          have hm := ih (by omega)
          have hd0 := hdiv0 m (by omega)
          rw [hd0, Int.zero_mul]
          omega
    exact hsub nV (by omega)
  have hdot : dotPairs (cleanGradPairs phi cleanEs) = 0 := by
    rw [HelmholtzProjection.dotPairs_cleanGrad_eq_edgeDotGrad, hadj, hzero]
  exact HelmholtzProjection.discrete_l2_pythagoras (cleanGradPairs phi cleanEs) hdot

theorem HelmholtzProjection.sumSq_nonneg_list (pairs : List (Int × Int)) :
    0 ≤ sumSqFst pairs ∧ 0 ≤ sumSqSnd pairs := by
  induction pairs with
  | nil => exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  | cons p rest ih =>
      rcases p with ⟨c, g⟩
      dsimp [sumSqFst, sumSqSnd]
      have hc := AlgHelpers.int_sq_nonneg c
      have hg := AlgHelpers.int_sq_nonneg g; rcases ih with ⟨i1, i2⟩
      exact ⟨by omega, by omega⟩

theorem HelmholtzProjection.helmholtz_energy_contraction (pairs : List (Int × Int))
    (h_orth : dotPairs pairs = 0) :
    sumSqFst pairs ≤ sumSqSum pairs ∧ sumSqSnd pairs ≤ sumSqSum pairs := by
  have hpy := HelmholtzProjection.discrete_l2_pythagoras pairs h_orth
  rcases HelmholtzProjection.sumSq_nonneg_list pairs with ⟨h1, h2⟩
  exact ⟨by omega, by omega⟩

end HodgeVol3
