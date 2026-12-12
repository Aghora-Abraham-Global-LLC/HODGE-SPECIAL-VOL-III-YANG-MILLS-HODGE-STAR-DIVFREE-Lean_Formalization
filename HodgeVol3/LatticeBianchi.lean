import HodgeVol3.AlgHelpers

namespace HodgeVol3

-- Blueprint Theorem 6 (Exact Published Signature)
theorem LatticeBianchi.mat2_cyclic_trace_gauge_invariance
    (m00 m01 m10 m11 n00 n01 n10 n11 : Int) :
    (m00 * n00 + m01 * n10 + m10 * n01 + m11 * n11) =
    (n00 * m00 + n01 * m10 + n10 * m01 + n11 * m11) := by
  simp only [Int.mul_comm]
  omega

theorem LatticeBianchi.mat3_cyclic_trace_gauge_invariance
    (m00 m01 m02 m10 m11 m12 m20 m21 m22
     n00 n01 n02 n10 n11 n12 n20 n21 n22 : Int) :
    (m00 * n00 + m01 * n10 + m02 * n20 +
     m10 * n01 + m11 * n11 + m12 * n21 +
     m20 * n02 + m21 * n12 + m22 * n22) =
    (n00 * m00 + n01 * m10 + n02 * m20 +
     n10 * m01 + n11 * m11 + n12 * m21 +
     n20 * m02 + n21 * m12 + n22 * m22) := by
  simp only [Int.mul_comm]
  omega

structure Mat2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
  deriving DecidableEq

def eye2 : Mat2 := { a00 := 1, a01 := 0, a10 := 0, a11 := 1 }
def tr2 (M : Mat2) : Int := M.a00 + M.a11
def det2 (M : Mat2) : Int := M.a00 * M.a11 - M.a01 * M.a10

def mul2 (A B : Mat2) : Mat2 :=
  { a00 := A.a00 * B.a00 + A.a01 * B.a10,
    a01 := A.a00 * B.a01 + A.a01 * B.a11,
    a10 := A.a10 * B.a00 + A.a11 * B.a10,
    a11 := A.a10 * B.a01 + A.a11 * B.a11 }

theorem LatticeBianchi.mat2_eq {a0 a1 a2 a3 b0 b1 b2 b3 : Int}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) :
    Mat2.mk a0 a1 a2 a3 = Mat2.mk b0 b1 b2 b3 := by
  subst h0 h1 h2 h3
  rfl

theorem LatticeBianchi.mat2_mul_assoc (A B C : Mat2) :
    mul2 (mul2 A B) C = mul2 A (mul2 B C) := by
  cases A; cases B; cases C
  dsimp [mul2]
  apply LatticeBianchi.mat2_eq <;>
    (simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega)

theorem LatticeBianchi.mat2_mul_eye (M : Mat2) :
    mul2 M eye2 = M ∧ mul2 eye2 M = M := by
  cases M
  constructor
  · dsimp [mul2, eye2]
    apply LatticeBianchi.mat2_eq <;>
      (simp only [Int.mul_one, Int.mul_zero]; omega)
  · dsimp [mul2, eye2]
    apply LatticeBianchi.mat2_eq <;>
      (simp only [Int.one_mul, Int.zero_mul]; omega)

theorem LatticeBianchi.mat2_gauge_conjugation_trace_invariance
    (G H M : Mat2) (hinv : mul2 H G = eye2) :
    tr2 (mul2 G (mul2 M H)) = tr2 M := by
  have hcyc : tr2 (mul2 G (mul2 M H)) = tr2 (mul2 (mul2 M H) G) := by
    cases G; cases H; cases M
    dsimp [tr2, mul2]
    simp only [Int.mul_comm]
    omega
  rw [hcyc, LatticeBianchi.mat2_mul_assoc M H G, hinv, (LatticeBianchi.mat2_mul_eye M).1]

def letterInv : Nat × Bool → Nat × Bool
  | (e, b) => (e, !b)

def isInversePair (x y : Nat × Bool) : Bool :=
  x.1 == y.1 && x.2 != y.2

def cancelStep : Nat × Bool → List (Nat × Bool) → List (Nat × Bool)
  | x, [] => [x]
  | x, y :: rest => if isInversePair x y then rest else x :: y :: rest

def reduceWord : List (Nat × Bool) → List (Nat × Bool)
  | [] => []
  | x :: xs => cancelStep x (reduceWord xs)

def wordInv : List (Nat × Bool) → List (Nat × Bool)
  | [] => []
  | x :: xs => wordInv xs ++ [letterInv x]

def edgeEnds : Nat → Nat × Nat
  | 0 => (0, 1)  | 1 => (0, 2)  | 2 => (0, 4)  | 3 => (2, 3)
  | 4 => (4, 5)  | 5 => (6, 7)  | 6 => (1, 3)  | 7 => (4, 6)
  | 8 => (5, 7)  | 9 => (1, 5)  | 10 => (2, 6) | 11 => (3, 7)
  | _ => (0, 0)

def plaquette_xy0 : List (Nat × Bool) := [(0, true), (6, true), (3, false), (1, false)]
def plaquette_yz0 : List (Nat × Bool) := [(1, true), (10, true), (7, false), (2, false)]
def plaquette_zx0 : List (Nat × Bool) := [(2, true), (4, true), (9, false), (0, false)]
def cubeDiagP : List (Nat × Bool) := [(0, true), (6, true), (11, true)]
def plaquette_y1 : List (Nat × Bool) := [(11, false), (3, false), (10, true), (5, true)]
def plaquette_z1 : List (Nat × Bool) := [(5, false), (7, false), (4, true), (8, true)]
def plaquette_x1 : List (Nat × Bool) := [(8, false), (9, false), (6, true), (11, true)]

def W_lower : List (Nat × Bool) := plaquette_xy0 ++ plaquette_yz0 ++ plaquette_zx0
def W_upper : List (Nat × Bool) :=
  cubeDiagP ++ plaquette_y1 ++ plaquette_z1 ++ plaquette_x1 ++ wordInv cubeDiagP

def applySiteGaugeLetter : Nat × Bool → List (Nat × Bool)
  | (e, true) =>
      let (u, v) := edgeEnds e
      [(100 + u, true), (e, true), (100 + v, false)]
  | (e, false) =>
      let (u, v) := edgeEnds e
      [(100 + v, true), (e, false), (100 + u, false)]

def applySiteGaugeWord (w : List (Nat × Bool)) : List (Nat × Bool) :=
  (w.map applySiteGaugeLetter).flatten

theorem LatticeBianchi.cube_bianchi_free_group_closure :
    (reduceWord W_lower = reduceWord W_upper) ∧
    (reduceWord (W_lower ++ wordInv W_upper) = []) := by
  decide

theorem LatticeBianchi.site_gauge_covariance_8_corner :
    (reduceWord (applySiteGaugeWord plaquette_xy0) =
       [(100, true)] ++ reduceWord plaquette_xy0 ++ [(100, false)]) ∧
    (reduceWord (applySiteGaugeWord W_lower) =
       [(100, true)] ++ reduceWord W_lower ++ [(100, false)]) ∧
    (reduceWord (applySiteGaugeWord W_lower ++ wordInv (applySiteGaugeWord W_upper)) = []) := by
  decide

end HodgeVol3
