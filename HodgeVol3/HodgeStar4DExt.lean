import HodgeVol3.HodgeStar4D

namespace HodgeVol3

def matDot : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + matDot xs ys
  | _, _ => 0

def consCol : List Int → List (List Int) → List (List Int)
  | x :: xs, r :: rs => (x :: r) :: consCol xs rs
  | _, _ => []

def matTransposeAux (nCols : Nat) : List (List Int) → List (List Int)
  | [] => List.replicate nCols []
  | r :: rs => consCol r (matTransposeAux nCols rs)

def matTranspose : List (List Int) → List (List Int)
  | [] => []
  | r :: rs => consCol r (matTransposeAux r.length rs)

def matMul (A B : List (List Int)) : List (List Int) :=
  let Bt := matTranspose B
  A.map (fun r => Bt.map (matDot r))

def matTraceAux (i : Nat) : List (List Int) → Int
  | [] => 0
  | r :: rs => r.getD i 0 + matTraceAux (i + 1) rs

def matTrace (M : List (List Int)) : Int := matTraceAux 0 M

def dropCol : Nat → List Int → List Int
  | _, [] => []
  | 0, _ :: xs => xs
  | j + 1, x :: xs => x :: dropCol j xs

def detRow (subdet : List (List Int) → Int)
    (j : Nat) (sgn : Int) (rs : List (List Int)) : List Int → Int
  | [] => 0
  | c :: cs =>
      let term := sgn * c * subdet (rs.map (dropCol j))
      term + detRow subdet (j + 1) (-sgn) rs cs

def detMat : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | k + 1, r :: rs => detRow (detMat k) 0 1 rs r

def eye6Mat : List (List Int) :=
  [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0],
   [0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]]

def negEye6Mat : List (List Int) :=
  [[-1,0,0,0,0,0],[0,-1,0,0,0,0],[0,0,-1,0,0,0],
   [0,0,0,-1,0,0],[0,0,0,0,-1,0],[0,0,0,0,0,-1]]

def starEuclidMat : List (List Int) :=
  [[0,0,0,0,0,1],[0,0,0,0,-1,0],[0,0,0,1,0,0],
   [0,0,1,0,0,0],[0,-1,0,0,0,0],[1,0,0,0,0,0]]

def starLorentzMat : List (List Int) :=
  [[0,0,0,0,0,-1],[0,0,0,0,1,0],[0,0,0,-1,0,0],
   [0,0,1,0,0,0],[0,-1,0,0,0,0],[1,0,0,0,0,0]]

def starPntMat : List (List Int) :=
  [[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],
   [1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0]]

def pntR3Mat : List (List Int) :=
  [[0,0,1],[0,-1,0],[1,0,0]]

def pntRMat : List (List Int) :=
  [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0],
   [0,0,0,0,0,1],[0,0,0,0,-1,0],[0,0,0,1,0,0]]

theorem HodgeStar4D.matrix6_invariants_and_detR_plus_one :
    And (matMul starEuclidMat starEuclidMat = eye6Mat)
        (And (matMul starLorentzMat starLorentzMat = negEye6Mat)
             (And (matMul pntRMat (matTranspose pntRMat) = eye6Mat)
                  (And (matMul (matMul pntRMat starPntMat) (matTranspose pntRMat) =
                          starEuclidMat)
                       (And (matTrace starEuclidMat = 0 ∧ matTrace starLorentzMat = 0)
                            (detMat 3 pntR3Mat = 1 ∧ detMat 6 pntRMat = 1 ∧
                             detMat 6 starEuclidMat = -1 ∧ detMat 6 starLorentzMat = 1))))) := by
  refine ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem HodgeStar4D.star_euclid_eigenbasis_span_and_orth :
    let e1 : Vec6 := { v0 := 1, v1 := 0, v2 := 0, v3 := 0, v4 := 0, v5 := 1 }
    let e2 : Vec6 := { v0 := 0, v1 := 1, v2 := 0, v3 := 0, v4 := -1, v5 := 0 }
    let e3 : Vec6 := { v0 := 0, v1 := 0, v2 := 1, v3 := 1, v4 := 0, v5 := 0 }
    let b1 : Vec6 := { v0 := 1, v1 := 0, v2 := 0, v3 := 0, v4 := 0, v5 := -1 }
    let b2 : Vec6 := { v0 := 0, v1 := 1, v2 := 0, v3 := 0, v4 := 1, v5 := 0 }
    let b3 : Vec6 := { v0 := 0, v1 := 0, v2 := 1, v3 := -1, v4 := 0, v5 := 0 }
    (starEuclidVec e1 = e1 ∧ starEuclidVec e2 = e2 ∧ starEuclidVec e3 = e3) ∧
    (starEuclidVec b1 = neg6 b1 ∧ starEuclidVec b2 = neg6 b2 ∧ starEuclidVec b3 = neg6 b3) ∧
    (dot6 e1 e2 = 0 ∧ dot6 e1 e3 = 0 ∧ dot6 e2 e3 = 0 ∧
     dot6 b1 b2 = 0 ∧ dot6 b1 b3 = 0 ∧ dot6 b2 b3 = 0 ∧
     dot6 e1 b1 = 0 ∧ dot6 e2 b2 = 0 ∧ dot6 e3 b3 = 0) := by
  decide

theorem HodgeStar4D.pnt_r3_eigenbasis_and_orth :
    let r3v1 : List Int := [1, 0, 1]
    let r3v2 : List Int := [0, 1, 0]
    let r3v3 : List Int := [1, 0, -1]
    (pntR3Mat.map (fun row => matDot row r3v1) = [1, 0, 1]) ∧
    (pntR3Mat.map (fun row => matDot row r3v2) = [0, -1, 0]) ∧
    (pntR3Mat.map (fun row => matDot row r3v3) = [-1, 0, 1]) ∧
    (matDot r3v1 r3v2 = 0 ∧ matDot r3v1 r3v3 = 0 ∧ matDot r3v2 r3v3 = 0) := by
  decide

theorem HodgeStar4D.em_lorentz_invariants_and_rs_energy (e1 e2 e3 b1 b2 b3 : Int) :
    let f : Vec6 := { v0 := e1, v1 := e2, v2 := e3, v3 := b3, v4 := -b2, v5 := b1 }
    (dot6 f (eta2MetricVec f) = (b1 * b1 + b2 * b2 + b3 * b3) - (e1 * e1 + e2 * e2 + e3 * e3)) ∧
    (dot6 f (starEuclidVec f) = 2 * (e1 * b1 + e2 * b2 + e3 * b3)) ∧
    (dot6 f f = (e1 * e1 + e2 * e2 + e3 * e3) + (b1 * b1 + b2 * b2 + b3 * b3)) := by
  dsimp [dot6, eta2MetricVec, starEuclidVec]
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have h1 : b1 * e1 = e1 * b1 := Int.mul_comm b1 e1
  have h2 : b2 * e2 = e2 * b2 := Int.mul_comm b2 e2
  have h3 : b3 * e3 = e3 * b3 := Int.mul_comm b3 e3
  refine ⟨by omega, by omega, by omega⟩

theorem HodgeStar4D.t4_euler_characteristic_and_betti (n4 : Int) :
    (n4 - 4 * n4 + 6 * n4 - 4 * n4 + n4 = 0) ∧
    (16 - 64 + 96 - 64 + 16 = (0 : Int)) ∧
    (16 - 15 = 1 ∧ 64 - 15 - 45 = 4 ∧ 96 - 45 - 45 = 6 ∧ 64 - 45 - 15 = 4 ∧ 16 - 15 = 1) := by
  refine ⟨by omega, rfl, rfl, rfl, rfl, rfl, rfl⟩

def t4Step (n k : Nat) : Nat := (k + 1) % n

theorem HodgeStar4D.t4_2_cubical_boundary_d1_d0_zero
    (n : Nat) (phi : Nat → Nat → Nat → Nat → Int) (x0 x1 x2 x3 : Nat) :
    let g0 (a b c d : Nat) := phi (t4Step n a) b c d - phi a b c d
    let g1 (a b c d : Nat) := phi a (t4Step n b) c d - phi a b c d
    let g2 (a b c d : Nat) := phi a b (t4Step n c) d - phi a b c d
    let g3 (a b c d : Nat) := phi a b c (t4Step n d) - phi a b c d
    (g0 x0 x1 x2 x3 + g1 (t4Step n x0) x1 x2 x3 - g0 x0 (t4Step n x1) x2 x3 - g1 x0 x1 x2 x3 = 0) ∧
    (g0 x0 x1 x2 x3 + g2 (t4Step n x0) x1 x2 x3 - g0 x0 x1 (t4Step n x2) x3 - g2 x0 x1 x2 x3 = 0) ∧
    (g0 x0 x1 x2 x3 + g3 (t4Step n x0) x1 x2 x3 - g0 x0 x1 x2 (t4Step n x3) - g3 x0 x1 x2 x3 = 0) ∧
    (g1 x0 x1 x2 x3 + g2 x0 (t4Step n x1) x2 x3 - g1 x0 x1 (t4Step n x2) x3 - g2 x0 x1 x2 x3 = 0) ∧
    (g1 x0 x1 x2 x3 + g3 x0 (t4Step n x1) x2 x3 - g1 x0 x1 x2 (t4Step n x3) - g3 x0 x1 x2 x3 = 0) ∧
    (g2 x0 x1 x2 x3 + g3 x0 x1 (t4Step n x2) x3 - g2 x0 x1 x2 (t4Step n x3) - g3 x0 x1 x2 x3 = 0) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem HodgeStar4D.t4_kunneth_poincare_polynomial (t : Int) :
    (1 + t) * (1 + t) * (1 + t) * (1 + t) =
    1 + 4 * t + 6 * (t * t) + 4 * (t * (t * t)) + t * (t * (t * t)) := by
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_assoc]
  omega

end HodgeVol3
