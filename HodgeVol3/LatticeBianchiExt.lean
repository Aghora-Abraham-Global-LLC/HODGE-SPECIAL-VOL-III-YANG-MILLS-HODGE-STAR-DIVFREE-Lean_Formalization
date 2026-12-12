import HodgeVol3.LatticeBianchi
import HodgeVol3.HelmholtzProjection

namespace HodgeVol3

structure Mat3 where
  a00 : Int
  a01 : Int
  a02 : Int
  a10 : Int
  a11 : Int
  a12 : Int
  a20 : Int
  a21 : Int
  a22 : Int
  deriving DecidableEq

def eye3 : Mat3 :=
  { a00 := 1, a01 := 0, a02 := 0,
    a10 := 0, a11 := 1, a12 := 0,
    a20 := 0, a21 := 0, a22 := 1 }

def tr3 (M : Mat3) : Int := M.a00 + M.a11 + M.a22

def mul3 (A B : Mat3) : Mat3 :=
  { a00 := A.a00 * B.a00 + A.a01 * B.a10 + A.a02 * B.a20,
    a01 := A.a00 * B.a01 + A.a01 * B.a11 + A.a02 * B.a21,
    a02 := A.a00 * B.a02 + A.a01 * B.a12 + A.a02 * B.a22,
    a10 := A.a10 * B.a00 + A.a11 * B.a10 + A.a12 * B.a20,
    a11 := A.a10 * B.a01 + A.a11 * B.a11 + A.a12 * B.a21,
    a12 := A.a10 * B.a02 + A.a11 * B.a12 + A.a12 * B.a22,
    a20 := A.a20 * B.a00 + A.a21 * B.a10 + A.a22 * B.a20,
    a21 := A.a20 * B.a01 + A.a21 * B.a11 + A.a22 * B.a21,
    a22 := A.a20 * B.a02 + A.a21 * B.a12 + A.a22 * B.a22 }

theorem LatticeBianchi.mat3_eq
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : Int}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2)
    (h3 : a3 = b3) (h4 : a4 = b4) (h5 : a5 = b5)
    (h6 : a6 = b6) (h7 : a7 = b7) (h8 : a8 = b8) :
    Mat3.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 = Mat3.mk b0 b1 b2 b3 b4 b5 b6 b7 b8 := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8
  rfl

theorem LatticeBianchi.mat3_mul_assoc (A B C : Mat3) :
    mul3 (mul3 A B) C = mul3 A (mul3 B C) := by
  cases A; cases B; cases C
  dsimp [mul3]
  apply LatticeBianchi.mat3_eq <;>
    (simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega)

theorem LatticeBianchi.mat3_mul_eye (M : Mat3) :
    mul3 M eye3 = M ∧ mul3 eye3 M = M := by
  cases M
  constructor
  · dsimp [mul3, eye3]
    apply LatticeBianchi.mat3_eq <;>
      (simp only [Int.mul_one, Int.mul_zero]; omega)
  · dsimp [mul3, eye3]
    apply LatticeBianchi.mat3_eq <;>
      (simp only [Int.one_mul, Int.zero_mul]; omega)

theorem LatticeBianchi.mat3_gauge_conjugation_trace_invariance
    (G H M : Mat3) (hinv : mul3 H G = eye3) :
    tr3 (mul3 G (mul3 M H)) = tr3 M := by
  have hcyc : tr3 (mul3 G (mul3 M H)) = tr3 (mul3 (mul3 M H) G) := by
    cases G; cases H; cases M
    dsimp [tr3, mul3]
    simp only [Int.mul_comm]
    omega
  rw [hcyc, LatticeBianchi.mat3_mul_assoc M H G, hinv, (LatticeBianchi.mat3_mul_eye M).1]

theorem LatticeBianchi.mat2_det_multiplicative (A B : Mat2) :
    det2 (mul2 A B) = det2 A * det2 B := by
  cases A with
  | mk a00 a01 a10 a11 =>
    cases B with
    | mk b00 b01 b10 b11 =>
      dsimp [det2, mul2]
      have ha10 : ∀ x y, x * (a10 * y) = a10 * (x * y) :=
        fun x y => AlgHelpers.int_mul_left_comm x a10 y
      have ha11 : ∀ x y, x * (a11 * y) = a11 * (x * y) :=
        fun x y => AlgHelpers.int_mul_left_comm x a11 y
      have hb0100 : b01 * b00 = b00 * b01 := Int.mul_comm b01 b00
      have hb1001 : b10 * b01 = b01 * b10 := Int.mul_comm b10 b01
      have hb1100 : b11 * b00 = b00 * b11 := Int.mul_comm b11 b00
      have hb1110 : b11 * b10 = b10 * b11 := Int.mul_comm b11 b10
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc,
                 ha10, ha11, hb0100, hb1001, hb1100, hb1110]
      omega

theorem LatticeBianchi.nonabelian_su2_su3_commutator_witness :
    let u2 : Mat2 := { a00 := 1, a01 := 1, a10 := 0, a11 := 1 }
    let v2 : Mat2 := { a00 := 1, a01 := 0, a10 := 1, a11 := 1 }
    let u3 : Mat3 := { a00 := 1, a01 := 1, a02 := 0, a10 := 0, a11 := 1, a12 := 0, a20 := 0, a21 := 0, a22 := 1 }
    let v3 : Mat3 := { a00 := 1, a01 := 0, a02 := 0, a10 := 0, a11 := 1, a12 := 1, a20 := 0, a21 := 0, a22 := 1 }
    (det2 u2 = 1 ∧ det2 v2 = 1 ∧ mul2 u2 v2 ≠ mul2 v2 u2) ∧
    (mul3 u3 v3 ≠ mul3 v3 u3) := by
  decide

theorem LatticeBianchi.all_six_faces_and_w_upper_8_corner_cov :
    (reduceWord (applySiteGaugeWord plaquette_yz0) =
       [(100, true)] ++ reduceWord plaquette_yz0 ++ [(100, false)]) ∧
    (reduceWord (applySiteGaugeWord plaquette_zx0) =
       [(100, true)] ++ reduceWord plaquette_zx0 ++ [(100, false)]) ∧
    (reduceWord (applySiteGaugeWord plaquette_y1) =
       [(107, true)] ++ reduceWord plaquette_y1 ++ [(107, false)]) ∧
    (reduceWord (applySiteGaugeWord plaquette_z1) =
       [(107, true)] ++ reduceWord plaquette_z1 ++ [(107, false)]) ∧
    (reduceWord (applySiteGaugeWord plaquette_x1) =
       [(107, true)] ++ reduceWord plaquette_x1 ++ [(107, false)]) ∧
    (reduceWord (applySiteGaugeWord W_upper) =
       [(100, true)] ++ reduceWord W_upper ++ [(100, false)]) := by
  decide

theorem LatticeBianchi.wordInv_involution (w : List (Nat × Bool)) :
    wordInv (wordInv w) = w := by
  have happ : ∀ u v, wordInv (u ++ v) = wordInv v ++ wordInv u := by
    intro u v
    induction u with
    | nil => dsimp [wordInv]; simp
    | cons x xs ih =>
        dsimp [wordInv]
        rw [ih, List.append_assoc]
  induction w with
  | nil => rfl
  | cons x xs ih =>
      rcases x with ⟨e, b⟩
      dsimp [wordInv]
      rw [happ, ih]
      cases b <;> rfl

theorem LatticeBianchi.wordInv_append (u v : List (Nat × Bool)) :
    wordInv (u ++ v) = wordInv v ++ wordInv u := by
  induction u with
  | nil => dsimp [wordInv]; simp
  | cons x xs ih =>
      dsimp [wordInv]
      rw [ih, List.append_assoc]

def isReduced : List (Nat × Bool) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rs => !isInversePair x y && isReduced (y :: rs)

private theorem pureNatBeqRefl : ∀ n : Nat, (n == n) = true | 0 => rfl | n + 1 => pureNatBeqRefl n
theorem LatticeBianchi.isInversePair_letterInv (x : Nat × Bool) :
    isInversePair x (letterInv x) = true := by
  rcases x with ⟨e, b⟩; dsimp [isInversePair, letterInv]; rw [pureNatBeqRefl e]; cases b <;> rfl

theorem LatticeBianchi.eq_letterInv_of_isInversePair {x y : Nat × Bool}
    (h : isInversePair x y = true) : y = letterInv x := by
  rcases x with ⟨e1, b1⟩
  rcases y with ⟨e2, b2⟩
  dsimp [isInversePair, letterInv] at *
  cases he : (e1 == e2)
  · rw [he] at h; cases h
  · have heq := natBeqTrueEq e1 e2 he
    subst heq
    rw [he] at h
    cases b1 <;> cases b2
    · cases h
    · rfl
    · rfl
    · cases h

theorem LatticeBianchi.isReduced_tail {x : Nat × Bool} {rs : List (Nat × Bool)}
    (h : isReduced (x :: rs) = true) : isReduced rs = true := by
  cases rs with
  | nil => rfl
  | cons y ys =>
      dsimp [isReduced] at h
      cases hp : isInversePair x y
      · rw [hp] at h; exact h
      · rw [hp] at h; cases h

theorem LatticeBianchi.cancelStep_preserves_reduced (x : Nat × Bool) :
    ∀ ys, isReduced ys = true → isReduced (cancelStep x ys) = true
  | [], _ => rfl
  | y :: rs, h => by
      dsimp [cancelStep]
      cases hp : isInversePair x y
      · dsimp [isReduced]; rw [hp]; exact h
      · exact LatticeBianchi.isReduced_tail h

theorem LatticeBianchi.reduceWord_isReduced (w : List (Nat × Bool)) :
    isReduced (reduceWord w) = true := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
      dsimp [reduceWord]
      exact LatticeBianchi.cancelStep_preserves_reduced x (reduceWord xs) ih

theorem LatticeBianchi.letterInv_involution (x : Nat × Bool) :
    letterInv (letterInv x) = x := by
  rcases x with ⟨e, b⟩
  cases b <;> rfl

theorem LatticeBianchi.cancelStep_inv_cancel (x : Nat × Bool) (r : List (Nat × Bool))
    (hr : isReduced r = true) :
    cancelStep x (cancelStep (letterInv x) r) = r := by
  cases r with
  | nil =>
      dsimp [cancelStep]
      rw [LatticeBianchi.isInversePair_letterInv x]; rfl
  | cons y rs =>
      dsimp [cancelStep]
      cases hp : isInversePair (letterInv x) y
      · dsimp [cancelStep]
        rw [LatticeBianchi.isInversePair_letterInv x]; rfl
      · have hy := LatticeBianchi.eq_letterInv_of_isInversePair hp
        rw [LatticeBianchi.letterInv_involution x] at hy
        subst hy
        cases rs with
        | nil => rfl
        | cons z zs =>
            dsimp [isReduced] at hr
            cases hz : isInversePair y z
            · dsimp [cancelStep]; rw [hz]; rfl
            · rw [hz] at hr; cases hr

theorem LatticeBianchi.cancelStep_reduceWord_append (x : Nat × Bool)
    (r v : List (Nat × Bool)) (hr : isReduced r = true) :
    cancelStep x (reduceWord (r ++ v)) = reduceWord (cancelStep x r ++ v) := by
  cases r with
  | nil => rfl
  | cons y rs =>
      dsimp [cancelStep]
      cases hp : isInversePair x y
      · rfl
      · have hy := LatticeBianchi.eq_letterInv_of_isInversePair hp
        subst hy
        dsimp [reduceWord]
        exact LatticeBianchi.cancelStep_inv_cancel x (reduceWord (rs ++ v))
          (LatticeBianchi.reduceWord_isReduced (rs ++ v))

theorem LatticeBianchi.reduceWord_append (u v : List (Nat × Bool)) :
    reduceWord (u ++ v) = reduceWord (reduceWord u ++ v) := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
      dsimp [reduceWord]
      rw [ih]
      exact LatticeBianchi.cancelStep_reduceWord_append x (reduceWord xs) v
        (LatticeBianchi.reduceWord_isReduced xs)

theorem LatticeBianchi.reduceWord_middle_cancel (u v : List (Nat × Bool)) (x : Nat × Bool) :
    reduceWord (u ++ x :: letterInv x :: v) = reduceWord (u ++ v) := by
  induction u with
  | nil =>
      dsimp [reduceWord]
      exact LatticeBianchi.cancelStep_inv_cancel x (reduceWord v)
        (LatticeBianchi.reduceWord_isReduced v)
  | cons a rest ih =>
      dsimp [reduceWord]
      rw [ih]

theorem LatticeBianchi.reduceWord_append_wordInv_nil (w : List (Nat × Bool)) :
    reduceWord (w ++ wordInv w) = [] := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
      dsimp [wordInv, reduceWord]
      rw [<- List.append_assoc, LatticeBianchi.reduceWord_append (xs ++ wordInv xs) [letterInv x], ih]
      dsimp [reduceWord, cancelStep]
      rw [LatticeBianchi.isInversePair_letterInv x]; rfl

end HodgeVol3
