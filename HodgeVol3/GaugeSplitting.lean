import HodgeVol3.HodgeStar4D

namespace HodgeVol3

def projPlus2 (v : Vec6) : Vec6 := add6 v (starEuclidVec v)
def projMinus2 (v : Vec6) : Vec6 := sub6 v (starEuclidVec v)

-- Blueprint Theorem 2 (Exact Published Signature)
theorem GaugeSplitting.projector_6d_idempotence_and_bogomolnyi
    (v : Vec6) :
    And (add6 (projPlus2 v) (projMinus2 v) = add6 v v)
        (And (projPlus2 (projMinus2 v) =
                { v0 := 0, v1 := 0, v2 := 0,
                  v3 := 0, v4 := 0, v5 := 0 })
             (And (dot6 (projPlus2 v) (projMinus2 v) = 0)
                  (dot6 (projPlus2 v) (projPlus2 v) +
                   dot6 (projMinus2 v) (projMinus2 v) =
                   4 * dot6 v v))) := by
  cases v
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [add6, sub6, projPlus2, projMinus2, starEuclidVec] <;>
      (apply AlgHelpers.vec6_eq <;> omega)
  · dsimp [projPlus2, projMinus2, add6, sub6, starEuclidVec] <;>
      (apply AlgHelpers.vec6_eq <;> omega)
  · dsimp [dot6, projPlus2, projMinus2, add6, sub6, starEuclidVec]
    simp only [Int.add_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg]
    omega
  · dsimp [dot6, projPlus2, projMinus2, add6, sub6, starEuclidVec]
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg]
    omega

theorem GaugeSplitting.projector_idempotence (v : Vec6) :
    And (projPlus2 (projPlus2 v) = add6 (projPlus2 v) (projPlus2 v))
        (And (projMinus2 (projMinus2 v) = add6 (projMinus2 v) (projMinus2 v))
             (projMinus2 (projPlus2 v) = zeroVec6)) := by
  cases v
  refine ⟨?_, ?_, ?_⟩
  · dsimp [projPlus2, add6, starEuclidVec] <;> (apply AlgHelpers.vec6_eq <;> omega)
  · dsimp [projMinus2, add6, sub6, starEuclidVec] <;> (apply AlgHelpers.vec6_eq <;> omega)
  · dsimp [projMinus2, projPlus2, add6, sub6, starEuclidVec, zeroVec6] <;>
      (apply AlgHelpers.vec6_eq <;> omega)

theorem GaugeSplitting.projector_self_adjoint (u v : Vec6) :
    (dot6 (projPlus2 u) v = dot6 u (projPlus2 v)) ∧
    (dot6 (projMinus2 u) v = dot6 u (projMinus2 v)) := by
  cases u
  cases v
  constructor
  · dsimp [dot6, projPlus2, add6, starEuclidVec]
    simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
    omega
  · dsimp [dot6, projMinus2, sub6, starEuclidVec]
    simp only [Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg]
    omega

theorem GaugeSplitting.bogomolnyi_topological_difference (v : Vec6) :
    dot6 (projPlus2 v) (projPlus2 v) - dot6 (projMinus2 v) (projMinus2 v) =
    4 * dot6 v (starEuclidVec v) := by
  rcases v with ⟨v0, v1, v2, v3, v4, v5⟩
  dsimp [dot6, projPlus2, projMinus2, add6, sub6, starEuclidVec]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
             Int.neg_mul, Int.mul_neg]
  have h50 : v5 * v0 = v0 * v5 := Int.mul_comm v5 v0
  have h41 : v4 * v1 = v1 * v4 := Int.mul_comm v4 v1
  have h32 : v3 * v2 = v2 * v3 := Int.mul_comm v3 v2
  omega

theorem GaugeSplitting.bogomolnyi_inequality_single_fiber (v : Vec6) :
    (dot6 v (starEuclidVec v) ≤ dot6 v v) ∧
    (-dot6 v (starEuclidVec v) ≤ dot6 v v) := by
  have hdiff := GaugeSplitting.bogomolnyi_topological_difference v
  have hsum := (GaugeSplitting.projector_6d_idempotence_and_bogomolnyi v).2.2.2
  have hp : 0 ≤ dot6 (projPlus2 v) (projPlus2 v) := AlgHelpers.dot6_sq_nonneg _
  have hm : 0 ≤ dot6 (projMinus2 v) (projMinus2 v) := AlgHelpers.dot6_sq_nonneg _
  exact ⟨by omega, by omega⟩

theorem GaugeSplitting.su2_bogomolnyi_3color_split (f1 f2 f3 : Vec6) :
    (dot6 (projPlus2 f1) (projPlus2 f1) + dot6 (projPlus2 f2) (projPlus2 f2) +
     dot6 (projPlus2 f3) (projPlus2 f3)) +
    (dot6 (projMinus2 f1) (projMinus2 f1) + dot6 (projMinus2 f2) (projMinus2 f2) +
     dot6 (projMinus2 f3) (projMinus2 f3)) =
    4 * (dot6 f1 f1 + dot6 f2 f2 + dot6 f3 f3) := by
  have h1 := (GaugeSplitting.projector_6d_idempotence_and_bogomolnyi f1).2.2.2
  have h2 := (GaugeSplitting.projector_6d_idempotence_and_bogomolnyi f2).2.2.2
  have h3 := (GaugeSplitting.projector_6d_idempotence_and_bogomolnyi f3).2.2.2
  omega

end HodgeVol3
