import HodgeVol3.DyadicD106
import HodgeVol3.HodgeStar4DExt
import HodgeVol3.GaugeSplittingExt
import HodgeVol3.BpstInstantonExt
import HodgeVol3.HelmholtzProjection
import HodgeVol3.LatticeBianchiExt

namespace HodgeVol3

theorem CompletenessClosures.gate_v3_01_full_closure
    (v : Vec6) (e1 e2 e3 b1 b2 b3 n4 : Int) :
    (starEuclidVec (starEuclidVec v) = v) ∧
    (starLorentzVec (starLorentzVec v) = neg6 v) ∧
    (pntIntertwinerR (starPntVec (pntIntertwinerR v)) = starEuclidVec v) ∧
    (matMul (matMul pntRMat starPntMat) (matTranspose pntRMat) = starEuclidMat) ∧
    (detMat 6 pntRMat = 1 ∧ detMat 6 starEuclidMat = -1 ∧ detMat 6 starLorentzMat = 1) ∧
    (dot6 { v0 := e1, v1 := e2, v2 := e3, v3 := b3, v4 := -b2, v5 := b1 }
          (eta2MetricVec { v0 := e1, v1 := e2, v2 := e3, v3 := b3, v4 := -b2, v5 := b1 }) =
     (b1 * b1 + b2 * b2 + b3 * b3) - (e1 * e1 + e2 * e2 + e3 * e3)) ∧
    (n4 - 4 * n4 + 6 * n4 - 4 * n4 + n4 = 0) := by
  have hm := HodgeStar4D.matrix6_invariants_and_detR_plus_one
  have hdet := hm.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (HodgeStar4D.involution_intertwiner_and_helicity v e1 e2 e3 b1 b2 b3).1
  · exact HodgeStar4D.lorentz_complex_structure v
  · exact (HodgeStar4D.involution_intertwiner_and_helicity v e1 e2 e3 b1 b2 b3).2.1
  · exact hm.2.2.2.1
  · exact ⟨hdet.2.1, hdet.2.2.1, hdet.2.2.2⟩
  · exact (HodgeStar4D.em_lorentz_invariants_and_rs_energy e1 e2 e3 b1 b2 b3).1
  · exact (HodgeStar4D.t4_euler_characteristic_and_betti n4).1

theorem CompletenessClosures.gate_v3_02_full_closure (f1 f2 f3 : Vec6) :
    (dot6 (projPlus2 f1) (projMinus2 f1) = 0) ∧
    ((dot6 (projPlus2 f1) (projPlus2 f1) + dot6 (projPlus2 f2) (projPlus2 f2) +
      dot6 (projPlus2 f3) (projPlus2 f3)) +
     (dot6 (projMinus2 f1) (projMinus2 f1) + dot6 (projMinus2 f2) (projMinus2 f2) +
      dot6 (projMinus2 f3) (projMinus2 f3)) =
     4 * (dot6 f1 f1 + dot6 f2 f2 + dot6 f3 f3)) ∧
    (dot6 f1 (starEuclidVec f1) + dot6 f2 (starEuclidVec f2) +
     dot6 f3 (starEuclidVec f3) ≤
     dot6 f1 f1 + dot6 f2 f2 + dot6 f3 f3) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (GaugeSplitting.projector_6d_idempotence_and_bogomolnyi f1).2.2.1
  · exact GaugeSplitting.su2_bogomolnyi_3color_split f1 f2 f3
  · exact (GaugeSplitting.su2_3color_bogomolnyi_inequality f1 f2 f3).1

theorem CompletenessClosures.gate_v3_03_full_closure (x0 x1 x2 x3 rho : Int) :
    (starEuclidVec (FregColorVec 0 x0 x1 x2 x3 rho) = FregColorVec 0 x0 x1 x2 x3 rho) ∧
    (starEuclidVec (FregColorVec 1 x0 x1 x2 x3 rho) = FregColorVec 1 x0 x1 x2 x3 rho) ∧
    (starEuclidVec (FregColorVec 2 x0 x1 x2 x3 rho) = FregColorVec 2 x0 x1 x2 x3 rho) ∧
    (rotGaugeNum 0 0 x0 x1 x2 x3 + dgGaugeNum 0 0 x0 x1 x2 x3 *
       (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + rho * rho) =
     AsingNum 0 0 x0 x1 x2 x3 rho) ∧
    (5 * 12 + 8 * 30 + 5 * 12 = 18 * 20) ∧
    ((nhimTaylor5Num 22609 10000) ^ 6 > 650000 * (120 * 10000 ^ 5) ^ 6) := by
  have hsd := BpstInstanton.regular_bpst_curvature_selfdual_3colors x0 x1 x2 x3 rho
  have hga := BpstInstanton.quaternionic_gauge_equivalence_all x0 x1 x2 x3 rho
  exact ⟨hsd.1, hsd.2.1, hsd.2.2, hga.1, rfl, BpstInstanton.nhim_contraction_t30_bound⟩

theorem CompletenessClosures.gate_v3_04_full_closure
    (n : Nat) (phi : Nat → Nat → Nat → Int) (vx vy vz : Nat → Nat → Nat → Int)
    (x y z : Nat) (pairs : List (Int × Int)) (h_orth : dotPairs pairs = 0) :
    (t3CurlX n (t3GradX n phi) (t3GradY n phi) (t3GradZ n phi) x y z = 0) ∧
    (t3Div n (t3CurlX n vx vy vz) (t3CurlY n vx vy vz) (t3CurlZ n vx vy vz) x y z = 0) ∧
    (sumSqSum pairs = sumSqFst pairs + sumSqSnd pairs) ∧
    (2 ^ 53 > 9 * 10 ^ 15 ∧ 2 ^ 106 > 8 * 10 ^ 31) := by
  have hc := CubicalTorus3D.arbitrary_grid_curl_grad_and_div_curl_zero n phi vx vy vz x y z
  have hpy := HelmholtzProjection.discrete_l2_pythagoras pairs h_orth
  have hd := DyadicD106.d106_vs_f64_decade_separation
  exact ⟨hc.1, hc.2.2.2, hpy, ⟨hd.1, hd.2.1⟩⟩

theorem CompletenessClosures.gate_v3_05_full_closure
    (G2 H2 M2 : Mat2) (h2 : mul2 H2 G2 = eye2)
    (G3 H3 M3 : Mat3) (h3 : mul3 H3 G3 = eye3)
    (w : List (Nat × Bool)) :
    (tr2 (mul2 G2 (mul2 M2 H2)) = tr2 M2) ∧
    (tr3 (mul3 G3 (mul3 M3 H3)) = tr3 M3) ∧
    (reduceWord (W_lower ++ wordInv W_upper) = []) ∧
    (reduceWord (w ++ wordInv w) = []) := by
  exact ⟨LatticeBianchi.mat2_gauge_conjugation_trace_invariance G2 H2 M2 h2,
         LatticeBianchi.mat3_gauge_conjugation_trace_invariance G3 H3 M3 h3,
         LatticeBianchi.cube_bianchi_free_group_closure.2,
         LatticeBianchi.reduceWord_append_wordInv_nil w⟩

theorem CompletenessClosures.master_vol3_all_5_gates_closure
    (v f1 f2 f3 : Vec6) (e1 e2 e3 b1 b2 b3 x0 x1 x2 x3 rho : Int)
    (pairs : List (Int × Int)) (h_orth : dotPairs pairs = 0) :
    (starEuclidVec (starEuclidVec v) = v) ∧
    (dot6 f1 (starEuclidVec f1) + dot6 f2 (starEuclidVec f2) +
     dot6 f3 (starEuclidVec f3) ≤ dot6 f1 f1 + dot6 f2 f2 + dot6 f3 f3) ∧
    (starEuclidVec (FregColorVec 0 x0 x1 x2 x3 rho) = FregColorVec 0 x0 x1 x2 x3 rho) ∧
    (sumSqSum pairs = sumSqFst pairs + sumSqSnd pairs) ∧
    (reduceWord (W_lower ++ wordInv W_upper) = []) := by
  exact ⟨(HodgeStar4D.involution_intertwiner_and_helicity v e1 e2 e3 b1 b2 b3).1,
         (GaugeSplitting.su2_3color_bogomolnyi_inequality f1 f2 f3).1,
         (BpstInstanton.regular_bpst_curvature_selfdual_3colors x0 x1 x2 x3 rho).1,
         HelmholtzProjection.discrete_l2_pythagoras pairs h_orth,
         LatticeBianchi.cube_bianchi_free_group_closure.2⟩

end HodgeVol3
