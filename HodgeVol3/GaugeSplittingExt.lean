import HodgeVol3.GaugeSplitting

namespace HodgeVol3

theorem GaugeSplitting.bogomolnyi_selfdual_saturation_iff (v : Vec6) :
    dot6 v v = dot6 v (starEuclidVec v) ↔ starEuclidVec v = v := by
  have hdiff := GaugeSplitting.bogomolnyi_topological_difference v
  have hsum := (GaugeSplitting.projector_6d_idempotence_and_bogomolnyi v).2.2.2
  have hz := AlgHelpers.dot6_sq_eq_zero_iff (projMinus2 v)
  constructor
  · intro heq
    have hm0 : dot6 (projMinus2 v) (projMinus2 v) = 0 := by omega
    have hpm : projMinus2 v = zeroVec6 := hz.mp hm0
    cases v
    dsimp [projMinus2, sub6, starEuclidVec, zeroVec6] at hpm ⊢
    injection hpm with h0 h1 h2 h3 h4 h5
    apply AlgHelpers.vec6_eq <;> omega
  · intro hsd
    have hpm : projMinus2 v = zeroVec6 := by
      cases v
      dsimp [starEuclidVec] at hsd
      injection hsd with h0 h1 h2 h3 h4 h5
      dsimp [projMinus2, sub6, starEuclidVec, zeroVec6] <;>
        (apply AlgHelpers.vec6_eq <;> omega)
    have hm0 : dot6 (projMinus2 v) (projMinus2 v) = 0 := hz.mpr hpm
    omega

theorem GaugeSplitting.bogomolnyi_antiselfdual_saturation_iff (v : Vec6) :
    dot6 v v = -dot6 v (starEuclidVec v) ↔ starEuclidVec v = neg6 v := by
  have hdiff := GaugeSplitting.bogomolnyi_topological_difference v
  have hsum := (GaugeSplitting.projector_6d_idempotence_and_bogomolnyi v).2.2.2
  have hz := AlgHelpers.dot6_sq_eq_zero_iff (projPlus2 v)
  constructor
  · intro heq
    have hp0 : dot6 (projPlus2 v) (projPlus2 v) = 0 := by omega
    have hpp : projPlus2 v = zeroVec6 := hz.mp hp0
    cases v
    dsimp [projPlus2, add6, starEuclidVec, zeroVec6, neg6] at hpp ⊢
    injection hpp with h0 h1 h2 h3 h4 h5
    apply AlgHelpers.vec6_eq <;> omega
  · intro hasd
    have hpp : projPlus2 v = zeroVec6 := by
      cases v
      dsimp [starEuclidVec, neg6] at hasd
      injection hasd with h0 h1 h2 h3 h4 h5
      dsimp [projPlus2, add6, starEuclidVec, zeroVec6] <;>
        (apply AlgHelpers.vec6_eq <;> omega)
    have hp0 : dot6 (projPlus2 v) (projPlus2 v) = 0 := hz.mpr hpp
    omega

theorem GaugeSplitting.su2_3color_bogomolnyi_inequality (f1 f2 f3 : Vec6) :
    let top := dot6 f1 (starEuclidVec f1) + dot6 f2 (starEuclidVec f2) +
               dot6 f3 (starEuclidVec f3)
    let act := dot6 f1 f1 + dot6 f2 f2 + dot6 f3 f3
    top ≤ act ∧ -top ≤ act := by
  rcases GaugeSplitting.bogomolnyi_inequality_single_fiber f1 with ⟨b1a, b1b⟩
  rcases GaugeSplitting.bogomolnyi_inequality_single_fiber f2 with ⟨b2a, b2b⟩
  rcases GaugeSplitting.bogomolnyi_inequality_single_fiber f3 with ⟨b3a, b3b⟩
  exact ⟨by omega, by omega⟩

theorem GaugeSplitting.su2_3color_saturation_iff (f1 f2 f3 : Vec6) :
    (dot6 f1 f1 + dot6 f2 f2 + dot6 f3 f3 =
     dot6 f1 (starEuclidVec f1) + dot6 f2 (starEuclidVec f2) +
     dot6 f3 (starEuclidVec f3)) ↔
    (starEuclidVec f1 = f1 ∧ starEuclidVec f2 = f2 ∧ starEuclidVec f3 = f3) := by
  constructor
  · intro heq
    rcases GaugeSplitting.bogomolnyi_inequality_single_fiber f1 with ⟨b1p, _⟩
    rcases GaugeSplitting.bogomolnyi_inequality_single_fiber f2 with ⟨b2p, _⟩
    rcases GaugeSplitting.bogomolnyi_inequality_single_fiber f3 with ⟨b3p, _⟩
    have e1 : dot6 f1 f1 = dot6 f1 (starEuclidVec f1) := by omega
    have e2 : dot6 f2 f2 = dot6 f2 (starEuclidVec f2) := by omega
    have e3 : dot6 f3 f3 = dot6 f3 (starEuclidVec f3) := by omega
    exact ⟨(GaugeSplitting.bogomolnyi_selfdual_saturation_iff f1).mp e1, (GaugeSplitting.bogomolnyi_selfdual_saturation_iff f2).mp e2, (GaugeSplitting.bogomolnyi_selfdual_saturation_iff f3).mp e3⟩
  · intro ⟨h1, h2, h3⟩
    rw [(GaugeSplitting.bogomolnyi_selfdual_saturation_iff f1).mpr h1, (GaugeSplitting.bogomolnyi_selfdual_saturation_iff f2).mpr h2, (GaugeSplitting.bogomolnyi_selfdual_saturation_iff f3).mpr h3]

theorem GaugeSplitting.benchmark_fa_exact_norms :
    let f1 : Vec6 := { v0 := 120, v1 := -50, v2 := 80, v3 := 80, v4 := 50, v5 := 120 }
    let f2 : Vec6 := { v0 := -30, v1 := 140, v2 := 25, v3 := -70, v4 := 90, v5 := -10 }
    let f3 : Vec6 := { v0 := 60, v1 := -110, v2 := 45, v3 := 15, v4 := 35, v5 := 75 }
    (starEuclidVec f1 = f1) ∧
    (dot6 f1 f1 = 46600 ∧ dot6 f2 f2 = 34225 ∧ dot6 f3 f3 = 24800) ∧
    (dot6 f1 f1 + dot6 f2 f2 + dot6 f3 f3 = 105625) ∧
    (dot6 (projPlus2 f1) (projMinus2 f1) + dot6 (projPlus2 f2) (projMinus2 f2) +
     dot6 (projPlus2 f3) (projMinus2 f3) = 0) := by
  decide

theorem GaugeSplitting.benchmark_fa_explicit_projections :
    let f1 : Vec6 := { v0 := 120, v1 := -50, v2 := 80, v3 := 80, v4 := 50, v5 := 120 }
    let f2 : Vec6 := { v0 := -30, v1 := 140, v2 := 25, v3 := -70, v4 := 90, v5 := -10 }
    let f3 : Vec6 := { v0 := 60, v1 := -110, v2 := 45, v3 := 15, v4 := 35, v5 := 75 }
    (projPlus2 f1 = add6 f1 f1 ∧ projMinus2 f1 = zeroVec6) ∧
    (projPlus2 f2 = { v0 := -40, v1 := 50, v2 := -45, v3 := -45, v4 := -50, v5 := -40 }) ∧
    (projMinus2 f2 = { v0 := -20, v1 := 230, v2 := 95, v3 := -95, v4 := 230, v5 := 20 }) ∧
    (dot6 (projPlus2 f1) (projPlus2 f1) + dot6 (projPlus2 f2) (projPlus2 f2) +
     dot6 (projPlus2 f3) (projPlus2 f3) +
     dot6 (projMinus2 f1) (projMinus2 f1) + dot6 (projMinus2 f2) (projMinus2 f2) +
     dot6 (projMinus2 f3) (projMinus2 f3) = 422500) := by
  decide

end HodgeVol3
