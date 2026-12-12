import HodgeVol3.BpstInstanton

namespace HodgeVol3

def FregColorVec (a : Nat) (x0 x1 x2 x3 rho : Int) : Vec6 :=
  { v0 := FregNum a 0 1 x0 x1 x2 x3 rho,
    v1 := FregNum a 0 2 x0 x1 x2 x3 rho,
    v2 := FregNum a 0 3 x0 x1 x2 x3 rho,
    v3 := FregNum a 1 2 x0 x1 x2 x3 rho,
    v4 := FregNum a 1 3 x0 x1 x2 x3 rho,
    v5 := FregNum a 2 3 x0 x1 x2 x3 rho }

theorem BpstInstanton.regular_bpst_curvature_selfdual_3colors (x0 x1 x2 x3 rho : Int) :
    (starEuclidVec (FregColorVec 0 x0 x1 x2 x3 rho) = FregColorVec 0 x0 x1 x2 x3 rho) ∧
    (starEuclidVec (FregColorVec 1 x0 x1 x2 x3 rho) = FregColorVec 1 x0 x1 x2 x3 rho) ∧
    (starEuclidVec (FregColorVec 2 x0 x1 x2 x3 rho) = FregColorVec 2 x0 x1 x2 x3 rho) := by
  have h := BpstInstanton.regular_bpst_curvature_all_components x0 x1 x2 x3 rho
  rcases h with ⟨h01, h02, h03, h12, h13, h23,
                 k01, k02, k03, k12, k13, k23,
                 l01, l02, l03, l12, l13, l23⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp [starEuclidVec, FregColorVec]; rw [h01, h02, h03, h12, h13, h23]; simp only [FregTargetNum, etaT]; apply AlgHelpers.vec6_eq <;> omega
  · dsimp [starEuclidVec, FregColorVec]; rw [k01, k02, k03, k12, k13, k23]; simp only [FregTargetNum, etaT]; apply AlgHelpers.vec6_eq <;> omega
  · dsimp [starEuclidVec, FregColorVec]; rw [l01, l02, l03, l12, l13, l23]; simp only [FregTargetNum, etaT]; apply AlgHelpers.vec6_eq <;> omega

structure GMat2 where
  a00 : GaussInt
  a01 : GaussInt
  a10 : GaussInt
  a11 : GaussInt
  deriving DecidableEq

theorem BpstInstanton.gMat2_eq {x00 x01 x10 x11 y00 y01 y10 y11 : GaussInt}
    (h0 : x00 = y00) (h1 : x01 = y01) (h2 : x10 = y10) (h3 : x11 = y11) :
    GMat2.mk x00 x01 x10 x11 = GMat2.mk y00 y01 y10 y11 := by
  subst h0 h1 h2 h3
  rfl

def gMat2Mul (A B : GMat2) : GMat2 :=
  { a00 := gAdd (gMul A.a00 B.a00) (gMul A.a01 B.a10),
    a01 := gAdd (gMul A.a00 B.a01) (gMul A.a01 B.a11),
    a10 := gAdd (gMul A.a10 B.a00) (gMul A.a11 B.a10),
    a11 := gAdd (gMul A.a10 B.a01) (gMul A.a11 B.a11) }

def gMat2Dag (A : GMat2) : GMat2 :=
  { a00 := gConj A.a00, a01 := gConj A.a10,
    a10 := gConj A.a01, a11 := gConj A.a11 }

def gMat2Det (A : GMat2) : GaussInt :=
  gSub (gMul A.a00 A.a11) (gMul A.a01 A.a10)

def quatMatrix (x0 x1 x2 x3 : Int) : GMat2 :=
  { a00 := { re := x0, im := x3 },
    a01 := { re := x2, im := x1 },
    a10 := { re := -x2, im := x1 },
    a11 := { re := x0, im := -x3 } }

theorem BpstInstanton.quaternionic_gauge_unitary_and_det (x0 x1 x2 x3 : Int) :
    let Q := quatMatrix x0 x1 x2 x3
    let r2 := x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3
    let r2I : GMat2 := { a00 := { re := r2, im := 0 }, a01 := { re := 0, im := 0 },
                         a10 := { re := 0, im := 0 }, a11 := { re := r2, im := 0 } }
    (gMat2Mul (gMat2Dag Q) Q = r2I) ∧
    (gMat2Mul Q (gMat2Dag Q) = r2I) ∧
    (gMat2Det Q = { re := r2, im := 0 }) := by
  dsimp [quatMatrix, gMat2Mul, gMat2Dag, gMat2Det, gAdd, gSub, gMul, gConj]
  have h10 : x1 * x0 = x0 * x1 := Int.mul_comm x1 x0
  have h20 : x2 * x0 = x0 * x2 := Int.mul_comm x2 x0
  have h30 : x3 * x0 = x0 * x3 := Int.mul_comm x3 x0
  have h21 : x2 * x1 = x1 * x2 := Int.mul_comm x2 x1
  have h31 : x3 * x1 = x1 * x3 := Int.mul_comm x3 x1
  have h32 : x3 * x2 = x2 * x3 := Int.mul_comm x3 x2
  refine ⟨?_, ?_, ?_⟩
  · apply BpstInstanton.gMat2_eq <;>
      (apply AlgHelpers.gaussInt_eq <;>
        (simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega))
  · apply BpstInstanton.gMat2_eq <;>
      (apply AlgHelpers.gaussInt_eq <;>
        (simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega))
  · apply AlgHelpers.gaussInt_eq <;>
      (simp only [Int.mul_neg]; omega)

def rotGaugeNum (a m : Nat) (x0 x1 x2 x3 : Int) : Int :=
  let xd := x0 * x0 - x1 * x1 - x2 * x2 - x3 * x3
  let v0 := etaX 0 m x0 x1 x2 x3
  let v1 := etaX 1 m x0 x1 x2 x3
  let v2 := etaX 2 m x0 x1 x2 x3
  let va := match a with | 0 => v0 | 1 => v1 | _ => v2
  let xa := match a with | 0 => x1 | 1 => x2 | _ => x3
  let dot_xv := x1 * v0 + x2 * v1 + x3 * v2
  let cross_a := match a with
    | 0 => x2 * v2 - x3 * v1
    | 1 => x3 * v0 - x1 * v2
    | _ => x1 * v1 - x2 * v0
  2 * (xd * va + 2 * xa * dot_xv - 2 * x0 * cross_a)

def dgGaugeNum (a m : Nat) (x0 x1 x2 x3 : Int) : Int :=
  -(2 * etaBarX a m x0 x1 x2 x3)

def AsingNum (a m : Nat) (x0 x1 x2 x3 rho : Int) : Int :=
  -(2 * etaBarX a m x0 x1 x2 x3) * (rho * rho)

theorem BpstInstanton.quaternionic_gauge_equivalence_all (x0 x1 x2 x3 rho : Int) :
    let D := x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + rho * rho
    (rotGaugeNum 0 0 x0 x1 x2 x3 + dgGaugeNum 0 0 x0 x1 x2 x3 * D = AsingNum 0 0 x0 x1 x2 x3 rho) ∧
    (rotGaugeNum 1 0 x0 x1 x2 x3 + dgGaugeNum 1 0 x0 x1 x2 x3 * D = AsingNum 1 0 x0 x1 x2 x3 rho) ∧
    (rotGaugeNum 2 0 x0 x1 x2 x3 + dgGaugeNum 2 0 x0 x1 x2 x3 * D = AsingNum 2 0 x0 x1 x2 x3 rho) ∧
    (rotGaugeNum 0 1 x0 x1 x2 x3 + dgGaugeNum 0 1 x0 x1 x2 x3 * D = AsingNum 0 1 x0 x1 x2 x3 rho) ∧
    (rotGaugeNum 1 1 x0 x1 x2 x3 + dgGaugeNum 1 1 x0 x1 x2 x3 * D = AsingNum 1 1 x0 x1 x2 x3 rho) ∧
    (rotGaugeNum 2 1 x0 x1 x2 x3 + dgGaugeNum 2 1 x0 x1 x2 x3 * D = AsingNum 2 1 x0 x1 x2 x3 rho) ∧
    (rotGaugeNum 0 2 x0 x1 x2 x3 + dgGaugeNum 0 2 x0 x1 x2 x3 * D = AsingNum 0 2 x0 x1 x2 x3 rho) ∧
    (rotGaugeNum 1 2 x0 x1 x2 x3 + dgGaugeNum 1 2 x0 x1 x2 x3 * D = AsingNum 1 2 x0 x1 x2 x3 rho) ∧
    (rotGaugeNum 2 2 x0 x1 x2 x3 + dgGaugeNum 2 2 x0 x1 x2 x3 * D = AsingNum 2 2 x0 x1 x2 x3 rho) ∧
    (rotGaugeNum 0 3 x0 x1 x2 x3 + dgGaugeNum 0 3 x0 x1 x2 x3 * D = AsingNum 0 3 x0 x1 x2 x3 rho) ∧
    (rotGaugeNum 1 3 x0 x1 x2 x3 + dgGaugeNum 1 3 x0 x1 x2 x3 * D = AsingNum 1 3 x0 x1 x2 x3 rho) ∧
    (rotGaugeNum 2 3 x0 x1 x2 x3 + dgGaugeNum 2 3 x0 x1 x2 x3 * D = AsingNum 2 3 x0 x1 x2 x3 rho) := by
  have h10 : x1 * x0 = x0 * x1 := Int.mul_comm x1 x0
  have h20 : x2 * x0 = x0 * x2 := Int.mul_comm x2 x0
  have h30 : x3 * x0 = x0 * x3 := Int.mul_comm x3 x0
  have h21 : x2 * x1 = x1 * x2 := Int.mul_comm x2 x1
  have h31 : x3 * x1 = x1 * x3 := Int.mul_comm x3 x1
  have h32 : x3 * x2 = x2 * x3 := Int.mul_comm x3 x2
  have hl10 : ∀ y, x1 * (x0 * y) = x0 * (x1 * y) := fun y => AlgHelpers.int_mul_left_comm x1 x0 y
  have hl20 : ∀ y, x2 * (x0 * y) = x0 * (x2 * y) := fun y => AlgHelpers.int_mul_left_comm x2 x0 y
  have hl30 : ∀ y, x3 * (x0 * y) = x0 * (x3 * y) := fun y => AlgHelpers.int_mul_left_comm x3 x0 y
  have hl21 : ∀ y, x2 * (x1 * y) = x1 * (x2 * y) := fun y => AlgHelpers.int_mul_left_comm x2 x1 y
  have hl31 : ∀ y, x3 * (x1 * y) = x1 * (x3 * y) := fun y => AlgHelpers.int_mul_left_comm x3 x1 y
  have hl32 : ∀ y, x3 * (x2 * y) = x2 * (x3 * y) := fun y => AlgHelpers.int_mul_left_comm x3 x2 y
  dsimp [rotGaugeNum, dgGaugeNum, AsingNum, etaX, etaBarX, etaT, etaBarT]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
             Int.neg_mul, Int.mul_neg, Int.mul_assoc,
             Int.zero_mul, Int.mul_zero, Int.one_mul,
             h10, h20, h30, h21, h31, h32,
             hl10, hl20, hl30, hl21, hl31, hl32]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem BpstInstanton.bpst_so4_energy_density_factor_96 (rho2 : Int) :
    let f0 := FregColorVec 0 0 0 0 0 rho2
    let f1 := FregColorVec 1 0 0 0 0 rho2
    let f2 := FregColorVec 2 0 0 0 0 rho2
    let r4 := rho2 * rho2 * (rho2 * rho2)
    dot6 f0 f0 + dot6 f1 f1 + dot6 f2 f2 = 96 * r4 := by
  have hc2 : ∀ y, rho2 * (2 * y) = 2 * (rho2 * y) :=
    fun y => AlgHelpers.int_mul_left_comm rho2 2 y
  dsimp [dot6, FregColorVec, FregNum, coordSel, etaX, etaT, eps3]
  simp only [Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg,
             Int.mul_assoc, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add, Int.sub_zero, Int.one_mul, hc2]
  omega

theorem BpstInstanton.gl3_quintic_exactness_universal (c0 c2 c4 oddPart : Int) :
    let pMinus := 25 * c0 + 15 * c2 + 9 * c4 - oddPart
    let pMid := 25 * c0
    let pPlus := 25 * c0 + 15 * c2 + 9 * c4 + oddPart
    5 * pMinus + 8 * pMid + 5 * pPlus = 15 * (30 * c0 + 10 * c2 + 6 * c4) := by
  omega

def nhimTaylor5Num (p q : Nat) : Nat :=
  120 * q ^ 5 + 120 * p * q ^ 4 + 60 * p ^ 2 * q ^ 3 +
  20 * p ^ 3 * q ^ 2 + 5 * p ^ 4 * q + p ^ 5

theorem BpstInstanton.nhim_contraction_t05_bound :
    nhimTaylor5Num 22609 10000 > 9 * (120 * 10000 ^ 5) := by
  decide

theorem BpstInstanton.nhim_contraction_t10_bound :
    (nhimTaylor5Num 22609 10000) ^ 2 > 85 * (120 * 10000 ^ 5) ^ 2 := by
  decide

theorem BpstInstanton.nhim_contraction_t20_bound :
    (nhimTaylor5Num 22609 10000) ^ 4 > 7500 * (120 * 10000 ^ 5) ^ 4 := by
  decide

theorem BpstInstanton.nhim_contraction_t30_bound :
    (nhimTaylor5Num 22609 10000) ^ 6 > 650000 * (120 * 10000 ^ 5) ^ 6 := by
  decide

end HodgeVol3
