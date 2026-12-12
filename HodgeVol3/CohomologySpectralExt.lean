import HodgeVol3.HodgeStar4DExt
import HodgeVol3.GaugeSplittingExt
import HodgeVol3.BpstInstantonExt
import HodgeVol3.CubicalTorus3D
import HodgeVol3.LatticeBianchiExt
namespace HodgeVol3
set_option linter.unusedSimpArgs false
def scale6 (c : Int) (v : Vec6) : Vec6 :=
  { v0 := c * v.v0, v1 := c * v.v1, v2 := c * v.v2,
    v3 := c * v.v3, v4 := c * v.v4, v5 := c * v.v5 }
theorem CohomologySpectralExt.starEuclidVec_scale (c : Int) (v : Vec6) :
    starEuclidVec (scale6 c v) = scale6 c (starEuclidVec v) := by
  rcases v with ⟨v0, v1, v2, v3, v4, v5⟩
  dsimp [starEuclidVec, scale6]; apply AlgHelpers.vec6_eq <;>
    simp only [Int.mul_neg] <;> rfl
theorem CohomologySpectralExt.starEuclidVec_add (u v : Vec6) :
    starEuclidVec (add6 u v) = add6 (starEuclidVec u) (starEuclidVec v) := by
  rcases u with ⟨u0,u1,u2,u3,u4,u5⟩; rcases v with ⟨v0,v1,v2,v3,v4,v5⟩
  dsimp [starEuclidVec, add6]; apply AlgHelpers.vec6_eq <;> omega
theorem CohomologySpectralExt.gauge_rotated_selfdual (a b c : Int) (u v w : Vec6)
    (hu : starEuclidVec u = u) (hv : starEuclidVec v = v)
    (hw : starEuclidVec w = w) :
    let rot := add6 (scale6 a u) (add6 (scale6 b v) (scale6 c w))
    starEuclidVec rot = rot := by
  dsimp; rw [CohomologySpectralExt.starEuclidVec_add,
    CohomologySpectralExt.starEuclidVec_add,
    CohomologySpectralExt.starEuclidVec_scale,
    CohomologySpectralExt.starEuclidVec_scale,
    CohomologySpectralExt.starEuclidVec_scale, hu, hv, hw]
theorem CohomologySpectralExt.thooft_parseval_completeness (v : Vec6) :
    (add6 (scale6 (dot6 v (etaToVec6 0)) (etaToVec6 0))
      (add6 (scale6 (dot6 v (etaToVec6 1)) (etaToVec6 1))
            (scale6 (dot6 v (etaToVec6 2)) (etaToVec6 2))) = projPlus2 v) ∧
    (add6 (scale6 (dot6 v (etaBarToVec6 0)) (etaBarToVec6 0))
      (add6 (scale6 (dot6 v (etaBarToVec6 1)) (etaBarToVec6 1))
            (scale6 (dot6 v (etaBarToVec6 2)) (etaBarToVec6 2))) = projMinus2 v) ∧
    (dot6 v (etaToVec6 0) * dot6 v (etaToVec6 0) +
     dot6 v (etaToVec6 1) * dot6 v (etaToVec6 1) +
     dot6 v (etaToVec6 2) * dot6 v (etaToVec6 2) +
     dot6 v (etaBarToVec6 0) * dot6 v (etaBarToVec6 0) +
     dot6 v (etaBarToVec6 1) * dot6 v (etaBarToVec6 1) +
     dot6 v (etaBarToVec6 2) * dot6 v (etaBarToVec6 2) = 2 * dot6 v v) := by
  have he0 : etaToVec6 0 = {v0:=1,v1:=0,v2:=0,v3:=0,v4:=0,v5:=1} := rfl
  have he1 : etaToVec6 1 = {v0:=0,v1:=1,v2:=0,v3:=0,v4:=-1,v5:=0} := rfl
  have he2 : etaToVec6 2 = {v0:=0,v1:=0,v2:=1,v3:=1,v4:=0,v5:=0} := rfl
  have hb0 : etaBarToVec6 0 = {v0:=1,v1:=0,v2:=0,v3:=0,v4:=0,v5:=-1} := rfl
  have hb1 : etaBarToVec6 1 = {v0:=0,v1:=1,v2:=0,v3:=0,v4:=1,v5:=0} := rfl
  have hb2 : etaBarToVec6 2 = {v0:=0,v1:=0,v2:=1,v3:=-1,v4:=0,v5:=0} := rfl
  rcases v with ⟨v0, v1, v2, v3, v4, v5⟩; refine ⟨?_, ?_, ?_⟩
  · rw [he0, he1, he2]; dsimp [add6, scale6, dot6, projPlus2, starEuclidVec]
    apply AlgHelpers.vec6_eq <;> simp only [Int.mul_one, Int.one_mul, Int.mul_zero,
      Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_neg, Int.neg_mul] <;> omega
  · rw [hb0, hb1, hb2]; dsimp [add6, scale6, dot6, projMinus2, sub6, starEuclidVec]
    apply AlgHelpers.vec6_eq <;> simp only [Int.mul_one, Int.one_mul, Int.mul_zero,
      Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_neg, Int.neg_mul] <;> omega
  · rw [he0, he1, he2, hb0, hb1, hb2]; dsimp [dot6]
    simp only [Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero,
      Int.zero_add, Int.mul_neg, Int.neg_mul, Int.add_mul, Int.mul_add, Int.sub_mul,
      Int.mul_sub]; have h50 := Int.mul_comm v5 v0
    have h41 := Int.mul_comm v4 v1; have h32 := Int.mul_comm v3 v2; omega
def det3 (M : Mat3) : Int :=
  M.a00*(M.a11*M.a22-M.a12*M.a21) - M.a01*(M.a10*M.a22-M.a12*M.a20) +
  M.a02*(M.a10*M.a21-M.a11*M.a20)
structure V3 where
  x : Int
  y : Int
  z : Int
def det3V (u v w : V3) : Int := u.x*(v.y*w.z-v.z*w.y)-u.y*(v.x*w.z-v.z*w.x)+u.z*(v.x*w.y-v.y*w.x)
def addV3 (u v : V3) : V3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def scV3 (a : Int) (u : V3) : V3 := ⟨a * u.x, a * u.y, a * u.z⟩
def linV3 (a b c : Int) (u v w : V3) : V3 := addV3 (scV3 a u) (addV3 (scV3 b v) (scV3 c w))
private theorem det3V_add1 (u1 u2 v w : V3) :
    det3V (addV3 u1 u2) v w = det3V u1 v w + det3V u2 v w := by
  dsimp [det3V, addV3]; simp only [Int.add_mul]; omega
private theorem det3V_sc1 (a : Int) (u v w : V3) :
    det3V (scV3 a u) v w = a * det3V u v w := by
  dsimp [det3V, scV3]; simp only [Int.mul_assoc, Int.mul_add, Int.mul_sub]
private theorem det3V_swap23 (u v w : V3) : det3V u w v = -det3V u v w := by
  dsimp [det3V]; rw [Int.mul_comm w.y v.z, Int.mul_comm w.z v.y, Int.mul_comm w.x v.z,
    Int.mul_comm w.z v.x, Int.mul_comm w.x v.y, Int.mul_comm w.y v.x]
  simp only [Int.mul_sub]; omega
private theorem det3V_swap12 (u v w : V3) : det3V v u w = -det3V u v w := by
  dsimp [det3V]; simp only [Int.mul_sub]
  rw [Int.mul_left_comm v.x u.y, Int.mul_left_comm v.x u.z, Int.mul_left_comm v.y u.x,
    Int.mul_left_comm v.y u.z, Int.mul_left_comm v.z u.x, Int.mul_left_comm v.z u.y]; omega
private theorem det3V_swap13 (u v w : V3) : det3V w v u = -det3V u v w := by
  rw [det3V_swap23, det3V_swap12, det3V_swap23]; omega
private theorem det3V_self12 (u w : V3) : det3V u u w = 0 := by have h := det3V_swap12 u u w; omega
private theorem det3V_self23 (u v : V3) : det3V u v v = 0 := by have h := det3V_swap23 u v v; omega
private theorem det3V_self13 (u v : V3) : det3V u v u = 0 := by have h := det3V_swap13 u v u; omega
private theorem det3V_add2 (u v1 v2 w : V3) : det3V u (addV3 v1 v2) w = det3V u v1 w + det3V u v2 w := by
  rw [det3V_swap12, det3V_add1, det3V_swap12 v1, det3V_swap12 v2]; omega
private theorem det3V_sc2 (a : Int) (u v w : V3) : det3V u (scV3 a v) w = a * det3V u v w := by
  rw [det3V_swap12, det3V_sc1, det3V_swap12 v u]; simp only [Int.mul_neg]
private theorem det3V_add3 (u v w1 w2 : V3) : det3V u v (addV3 w1 w2) = det3V u v w1 + det3V u v w2 := by
  rw [det3V_swap23, det3V_add2, det3V_swap23 u w1, det3V_swap23 u w2]; omega
private theorem det3V_sc3 (a : Int) (u v w : V3) : det3V u v (scV3 a w) = a * det3V u v w := by
  rw [det3V_swap23, det3V_sc2, det3V_swap23 u w v]; simp only [Int.mul_neg]
private theorem det3V_lin1 (a b c : Int) (u1 u2 u3 v w : V3) : det3V (linV3 a b c u1 u2 u3) v w = a * det3V u1 v w + b * det3V u2 v w + c * det3V u3 v w := by dsimp [linV3]; rw [det3V_add1, det3V_add1, det3V_sc1, det3V_sc1, det3V_sc1]; omega
private theorem det3V_lin2 (a b c : Int) (u v1 v2 v3 w : V3) : det3V u (linV3 a b c v1 v2 v3) w = a * det3V u v1 w + b * det3V u v2 w + c * det3V u v3 w := by dsimp [linV3]; rw [det3V_add2, det3V_add2, det3V_sc2, det3V_sc2, det3V_sc2]; omega
private theorem det3V_lin3 (a b c : Int) (u v w1 w2 w3 : V3) : det3V u v (linV3 a b c w1 w2 w3) = a * det3V u v w1 + b * det3V u v w2 + c * det3V u v w3 := by dsimp [linV3]; rw [det3V_add3, det3V_add3, det3V_sc3, det3V_sc3, det3V_sc3]; omega
def col0 (M : Mat3) : V3 := ⟨M.a00, M.a10, M.a20⟩
def col1 (M : Mat3) : V3 := ⟨M.a01, M.a11, M.a21⟩
def col2 (M : Mat3) : V3 := ⟨M.a02, M.a12, M.a22⟩
private theorem v3_mk_eq {a b c d e f : Int} (h1 : a = d) (h2 : b = e) (h3 : c = f) : V3.mk a b c = V3.mk d e f := by subst h1 h2 h3; rfl
private theorem mul3_dot (x0 x1 x2 y0 y1 y2 : Int) : x0*y0+x1*y1+x2*y2 = y0*x0+(y1*x1+y2*x2) := by rw [Int.mul_comm x0 y0, Int.mul_comm x1 y1, Int.mul_comm x2 y2]; omega
private theorem det3_eq_det3V (M : Mat3) : det3 M = det3V (col0 M) (col1 M) (col2 M) := by
  dsimp [det3, det3V, col0, col1, col2]; simp only [Int.mul_sub]
  have h1 := Int.mul_comm M.a21 M.a12; have h2 := Int.mul_left_comm M.a10 M.a01 M.a22
  have h3 : M.a10*(M.a21*M.a02) = M.a02*(M.a10*M.a21) := by rw [Int.mul_comm M.a21 M.a02, Int.mul_left_comm]
  have h4 : M.a20*(M.a01*M.a12) = M.a01*(M.a12*M.a20) := by rw [Int.mul_left_comm, Int.mul_comm M.a20 M.a12]
  have h5 : M.a20*(M.a11*M.a02) = M.a02*(M.a11*M.a20) := by rw [Int.mul_comm M.a11 M.a02, Int.mul_left_comm, Int.mul_comm M.a20 M.a11]
  rw [h1, h2, h3, h4, h5]; omega
theorem CohomologySpectralExt.det3_mul (A B : Mat3) : det3 (mul3 A B) = det3 A * det3 B := by
  have c0 : col0 (mul3 A B) = linV3 B.a00 B.a10 B.a20 (col0 A) (col1 A) (col2 A) := by dsimp [col0,col1,col2,mul3,linV3,addV3,scV3]; apply v3_mk_eq <;> exact mul3_dot _ _ _ _ _ _
  have c1 : col1 (mul3 A B) = linV3 B.a01 B.a11 B.a21 (col0 A) (col1 A) (col2 A) := by dsimp [col0,col1,col2,mul3,linV3,addV3,scV3]; apply v3_mk_eq <;> exact mul3_dot _ _ _ _ _ _
  have c2 : col2 (mul3 A B) = linV3 B.a02 B.a12 B.a22 (col0 A) (col1 A) (col2 A) := by dsimp [col0,col1,col2,mul3,linV3,addV3,scV3]; apply v3_mk_eq <;> exact mul3_dot _ _ _ _ _ _
  rw [det3_eq_det3V A, det3_eq_det3V B, det3_eq_det3V (mul3 A B), c0, c1, c2]
  rw [det3V_lin1]; simp only [det3V_lin2]; simp only [det3V_lin3, det3V_self12, det3V_self23, det3V_self13, Int.mul_zero, Int.add_zero, Int.zero_add]
  rw [det3V_swap23 (col1 A) (col0 A) (col2 A), det3V_swap12 (col0 A) (col2 A) (col1 A), det3V_swap23 (col0 A) (col1 A) (col2 A), det3V_swap12 (col0 A) (col1 A) (col2 A), det3V_swap13 (col0 A) (col1 A) (col2 A)]
  generalize det3V (col0 A) (col1 A) (col2 A) = D; rw [Int.mul_comm D _]
  dsimp [det3V, col0, col1, col2]; simp only [Int.mul_neg, Int.neg_neg, Int.mul_assoc, Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]; omega
theorem CohomologySpectralExt.det3_gauge_conjugation (G H M : Mat3)
    (h : mul3 H G = eye3) : det3 (mul3 G (mul3 M H)) = det3 M := by
  rw [CohomologySpectralExt.det3_mul, CohomologySpectralExt.det3_mul]
  have hg : det3 H * det3 G = 1 := by rw [← CohomologySpectralExt.det3_mul, h]; rfl
  have hc : det3 G * (det3 M * det3 H) = det3 M * (det3 H * det3 G) := by
    rw [Int.mul_left_comm, Int.mul_comm (det3 G) (det3 H)]
  rw [hc, hg, Int.mul_one]
def t3DivX (B : Nat → Int) (v : Nat) : Int :=
  let x := v % 3; let y := (v / 3) % 3; let z := v / 9
  B (t3Vid (x + 2) y z) - B (t3Vid x y z)
def t3DivY (B : Nat → Int) (v : Nat) : Int :=
  let x := v % 3; let y := (v / 3) % 3; let z := v / 9
  B (27 + t3Vid x (y + 2) z) - B (27 + t3Vid x y z)
def t3DivZ (B : Nat → Int) (v : Nat) : Int :=
  let x := v % 3; let y := (v / 3) % 3; let z := v / 9
  B (54 + t3Vid x y (z + 2)) - B (54 + t3Vid x y z)
def t3VertDivFn (B : Nat → Int) (v : Nat) : Int := t3DivX B v + t3DivY B v + t3DivZ B v
def t3Laplacian0Fn (phi : Nat → Int) (v : Nat) : Int := t3VertDivFn (t3EdgeGradFn phi) v
def t3EdgeCodiffFn (F : Nat → Int) (e : Nat) : Int :=
  let d := e / 27; let v := e % 27
  let x := v % 3; let y := (v / 3) % 3; let z := v / 9
  let fx a b c := t3Vid a b c; let fy a b c := 27 + t3Vid a b c; let fz a b c := 54 + t3Vid a b c
  match d with
  | 0 => (F (fz x y z) - F (fz x (y + 2) z)) + (F (fy x y (z + 2)) - F (fy x y z))
  | 1 => (F (fx x y z) - F (fx x y (z + 2))) + (F (fz (x + 2) y z) - F (fz x y z))
  | _ => (F (fy x y z) - F (fy (x + 2) y z)) + (F (fx x (y + 2) z) - F (fx x y z))
def sumRange (f : Nat → Int) : Nat → Int | 0 => 0 | n + 1 => sumRange f n + f n
def sum27 (f : Nat → Int) : Int :=
  (f 0 + f 1 + f 2) + (f 3 + f 4 + f 5) + (f 6 + f 7 + f 8) +
  (f 9 + f 10 + f 11) + (f 12 + f 13 + f 14) + (f 15 + f 16 + f 17) +
  (f 18 + f 19 + f 20) + (f 21 + f 22 + f 23) + (f 24 + f 25 + f 26)
private theorem sumRange_add (f : Nat → Int) (a : Nat) :
    ∀ b, sumRange f (a + b) = sumRange f a + sumRange (fun i => f (a + i)) b
  | 0 => by dsimp [sumRange]; omega
  | b + 1 => by dsimp [sumRange]; rw [sumRange_add f a b]; omega
private theorem sumRange27_eq (f : Nat → Int) : sumRange f 27 = sum27 f := by
  dsimp [sumRange, sum27]; omega
private theorem sum27_reorg (f : Nat → Int) : sum27 f =
    ((f 0 + f 3 + f 6) + (f 1 + f 4 + f 7) + (f 2 + f 5 + f 8)) +
    ((f 9 + f 12 + f 15) + (f 10 + f 13 + f 16) + (f 11 + f 14 + f 17)) +
    ((f 18 + f 21 + f 24) + (f 19 + f 22 + f 25) + (f 20 + f 23 + f 26)) := by
  dsimp [sum27]; omega
private theorem sum27_reorgZ (f : Nat → Int) : sum27 f =
    ((f 0 + f 9 + f 18) + (f 1 + f 10 + f 19) + (f 2 + f 11 + f 20)) +
    ((f 3 + f 12 + f 21) + (f 4 + f 13 + f 22) + (f 5 + f 14 + f 23)) +
    ((f 6 + f 15 + f 24) + (f 7 + f 16 + f 25) + (f 8 + f 17 + f 26)) := by
  dsimp [sum27]; omega
private theorem axis3_abel_sum (b0 b1 b2 p0 p1 p2 : Int) :
    b0 * (p1 - p0) + b1 * (p2 - p1) + b2 * (p0 - p2) =
    (b2 - b0) * p0 + (b0 - b1) * p1 + (b1 - b2) * p2 := by
  simp only [Int.mul_sub, Int.sub_mul]; omega
private theorem sumRange_split3 (B phi : Nat → Int) : ∀ n,
    sumRange (fun v => t3VertDivFn B v * phi v) n =
    sumRange (fun v => t3DivX B v * phi v) n + sumRange (fun v => t3DivY B v * phi v) n +
    sumRange (fun v => t3DivZ B v * phi v) n
  | 0 => rfl
  | n + 1 => by dsimp [sumRange]; rw [sumRange_split3 B phi n]; change _ = _; simp only [t3VertDivFn, Int.add_mul]; omega
private theorem trX (B phi : Nat → Int) (v0 v1 v2 : Nat)
    (h0 : t3EdgeGradFn phi v0 = phi v1 - phi v0) (h1 : t3EdgeGradFn phi v1 = phi v2 - phi v1)
    (h2 : t3EdgeGradFn phi v2 = phi v0 - phi v2) (d0 : t3DivX B v0 = B v2 - B v0)
    (d1 : t3DivX B v1 = B v0 - B v1) (d2 : t3DivX B v2 = B v1 - B v2) :
    B v0 * t3EdgeGradFn phi v0 + B v1 * t3EdgeGradFn phi v1 + B v2 * t3EdgeGradFn phi v2 =
    t3DivX B v0 * phi v0 + t3DivX B v1 * phi v1 + t3DivX B v2 * phi v2 := by
  rw [h0, h1, h2, d0, d1, d2]; exact axis3_abel_sum _ _ _ _ _ _
private theorem trY (B phi : Nat → Int) (v0 v1 v2 : Nat)
    (h0 : t3EdgeGradFn phi (27+v0) = phi v1 - phi v0) (h1 : t3EdgeGradFn phi (27+v1) = phi v2 - phi v1)
    (h2 : t3EdgeGradFn phi (27+v2) = phi v0 - phi v2) (d0 : t3DivY B v0 = B (27+v2) - B (27+v0))
    (d1 : t3DivY B v1 = B (27+v0) - B (27+v1)) (d2 : t3DivY B v2 = B (27+v1) - B (27+v2)) :
    B (27+v0) * t3EdgeGradFn phi (27+v0) + B (27+v1) * t3EdgeGradFn phi (27+v1) +
      B (27+v2) * t3EdgeGradFn phi (27+v2) =
    t3DivY B v0 * phi v0 + t3DivY B v1 * phi v1 + t3DivY B v2 * phi v2 := by
  rw [h0, h1, h2, d0, d1, d2]; exact axis3_abel_sum _ _ _ _ _ _
private theorem trZ (B phi : Nat → Int) (v0 v1 v2 : Nat)
    (h0 : t3EdgeGradFn phi (54+v0) = phi v1 - phi v0) (h1 : t3EdgeGradFn phi (54+v1) = phi v2 - phi v1)
    (h2 : t3EdgeGradFn phi (54+v2) = phi v0 - phi v2) (d0 : t3DivZ B v0 = B (54+v2) - B (54+v0))
    (d1 : t3DivZ B v1 = B (54+v0) - B (54+v1)) (d2 : t3DivZ B v2 = B (54+v1) - B (54+v2)) :
    B (54+v0) * t3EdgeGradFn phi (54+v0) + B (54+v1) * t3EdgeGradFn phi (54+v1) +
      B (54+v2) * t3EdgeGradFn phi (54+v2) =
    t3DivZ B v0 * phi v0 + t3DivZ B v1 * phi v1 + t3DivZ B v2 * phi v2 := by
  rw [h0, h1, h2, d0, d1, d2]; exact axis3_abel_sum _ _ _ _ _ _
theorem CohomologySpectralExt.t3_3_adjoint_edge_div (B phi : Nat → Int) :
    sumRange (fun e => B e * t3EdgeGradFn phi e) 81 =
    sumRange (fun v => t3VertDivFn B v * phi v) 27 := by
  let f := fun e => B e * t3EdgeGradFn phi e
  have h81 : sumRange f 81 = sumRange f 27 + sumRange (fun i => f (27 + i)) 27 +
      sumRange (fun i => f (54 + i)) 27 := by rw [sumRange_add f 54 27, sumRange_add f 27 27]
  have hx : sum27 f = sum27 (fun v => t3DivX B v * phi v) := by
    dsimp [sum27, f]
    rw [trX B phi 0 1 2 rfl rfl rfl rfl rfl rfl, trX B phi 3 4 5 rfl rfl rfl rfl rfl rfl,
      trX B phi 6 7 8 rfl rfl rfl rfl rfl rfl, trX B phi 9 10 11 rfl rfl rfl rfl rfl rfl,
      trX B phi 12 13 14 rfl rfl rfl rfl rfl rfl, trX B phi 15 16 17 rfl rfl rfl rfl rfl rfl,
      trX B phi 18 19 20 rfl rfl rfl rfl rfl rfl, trX B phi 21 22 23 rfl rfl rfl rfl rfl rfl,
      trX B phi 24 25 26 rfl rfl rfl rfl rfl rfl]
  have hy : sum27 (fun i => f (27 + i)) = sum27 (fun v => t3DivY B v * phi v) := by
    rw [sum27_reorg, sum27_reorg (fun v => t3DivY B v * phi v)]; dsimp [f]
    rw [trY B phi 0 3 6 rfl rfl rfl rfl rfl rfl, trY B phi 1 4 7 rfl rfl rfl rfl rfl rfl,
      trY B phi 2 5 8 rfl rfl rfl rfl rfl rfl, trY B phi 9 12 15 rfl rfl rfl rfl rfl rfl,
      trY B phi 10 13 16 rfl rfl rfl rfl rfl rfl, trY B phi 11 14 17 rfl rfl rfl rfl rfl rfl,
      trY B phi 18 21 24 rfl rfl rfl rfl rfl rfl, trY B phi 19 22 25 rfl rfl rfl rfl rfl rfl,
      trY B phi 20 23 26 rfl rfl rfl rfl rfl rfl]
  have hz : sum27 (fun i => f (54 + i)) = sum27 (fun v => t3DivZ B v * phi v) := by
    rw [sum27_reorgZ, sum27_reorgZ (fun v => t3DivZ B v * phi v)]; dsimp [f]
    rw [trZ B phi 0 9 18 rfl rfl rfl rfl rfl rfl, trZ B phi 1 10 19 rfl rfl rfl rfl rfl rfl,
      trZ B phi 2 11 20 rfl rfl rfl rfl rfl rfl, trZ B phi 3 12 21 rfl rfl rfl rfl rfl rfl,
      trZ B phi 4 13 22 rfl rfl rfl rfl rfl rfl, trZ B phi 5 14 23 rfl rfl rfl rfl rfl rfl,
      trZ B phi 6 15 24 rfl rfl rfl rfl rfl rfl, trZ B phi 7 16 25 rfl rfl rfl rfl rfl rfl,
      trZ B phi 8 17 26 rfl rfl rfl rfl rfl rfl]
  rw [h81, sumRange_split3, sumRange27_eq, sumRange27_eq, sumRange27_eq,
    sumRange27_eq, sumRange27_eq, sumRange27_eq, hx, hy, hz]
private theorem sumRange_sq_nonneg (f : Nat → Int) : ∀ n, 0 ≤ sumRange (fun i => f i * f i) n
  | 0 => Int.le_refl 0
  | n + 1 => Int.add_nonneg (sumRange_sq_nonneg f n) (AlgHelpers.int_sq_nonneg (f n))
theorem CohomologySpectralExt.t3_3_laplacian0_pos_semidef (phi : Nat → Int) :
    sumRange (fun v => t3Laplacian0Fn phi v * phi v) 27 =
    sumRange (fun e => t3EdgeGradFn phi e * t3EdgeGradFn phi e) 81 ∧
    0 ≤ sumRange (fun v => t3Laplacian0Fn phi v * phi v) 27 := by
  have hadj := CohomologySpectralExt.t3_3_adjoint_edge_div (t3EdgeGradFn phi) phi
  refine ⟨hadj.symm, ?_⟩; dsimp [t3Laplacian0Fn]; rw [← hadj]; exact sumRange_sq_nonneg (t3EdgeGradFn phi) 81
def h1x (e : Nat) : Int := if e < 27 then 1 else 0
def h1y (e : Nat) : Int := if 27 ≤ e && e < 54 then 1 else 0
def h1z (e : Nat) : Int := if 54 ≤ e then 1 else 0
def h2x (f : Nat) : Int := if f < 27 then 1 else 0
def h2y (f : Nat) : Int := if 27 ≤ f && f < 54 then 1 else 0
def h2z (f : Nat) : Int := if 54 ≤ f then 1 else 0
def dot27 (f g : Nat → Int) (o : Nat) : Int := sum27 (fun i => f (o+i) * g (o+i))
def all81 (p : Nat → Bool) : Bool := (List.range 27).all (fun i => p i && p (27+i) && p (54+i))
def dotRange (f g : Nat → Int) (_ : Nat) : Int := dot27 f g 0 + dot27 f g 27 + dot27 f g 54
theorem CohomologySpectralExt.t3_3_harmonic_1forms_closed_coclosed_orth :
    all81 (fun f => intBeq3 (t3FaceCurlFn h1x f) 0) = true ∧
    all81 (fun f => intBeq3 (t3FaceCurlFn h1y f) 0) = true ∧
    all81 (fun f => intBeq3 (t3FaceCurlFn h1z f) 0) = true ∧
    (List.range 27).all (fun v => intBeq3 (t3VertDivFn h1x v) 0) = true ∧
    (List.range 27).all (fun v => intBeq3 (t3VertDivFn h1y v) 0) = true ∧
    (List.range 27).all (fun v => intBeq3 (t3VertDivFn h1z v) 0) = true ∧
    (dotRange h1x h1x 81 = 27 ∧ dotRange h1y h1y 81 = 27 ∧ dotRange h1z h1z 81 = 27) ∧
    (dotRange h1x h1y 81 = 0 ∧ dotRange h1x h1z 81 = 0 ∧ dotRange h1y h1z 81 = 0) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
theorem CohomologySpectralExt.t3_3_harmonic_1forms_cohomologically_independent
    (cx cy cz : Int) (phi : Nat → Int)
    (h : ∀ e, e < 81 → cx * h1x e + cy * h1y e + cz * h1z e = t3EdgeGradFn phi e) :
    cx = 0 ∧ cy = 0 ∧ cz = 0 := by
  have e0 := h 0 (by decide); have e1 := h 1 (by decide); have e2 := h 2 (by decide)
  change cx * 1 + cy * 0 + cz * 0 = phi 1 - phi 0 at e0
  change cx * 1 + cy * 0 + cz * 0 = phi 2 - phi 1 at e1
  change cx * 1 + cy * 0 + cz * 0 = phi 0 - phi 2 at e2
  have y0 := h 27 (by decide); have y1 := h 30 (by decide); have y2 := h 33 (by decide)
  change cx * 0 + cy * 1 + cz * 0 = phi 3 - phi 0 at y0
  change cx * 0 + cy * 1 + cz * 0 = phi 6 - phi 3 at y1
  change cx * 0 + cy * 1 + cz * 0 = phi 0 - phi 6 at y2
  have z0 := h 54 (by decide); have z1 := h 63 (by decide); have z2 := h 72 (by decide)
  change cx * 0 + cy * 0 + cz * 1 = phi 9 - phi 0 at z0
  change cx * 0 + cy * 0 + cz * 1 = phi 18 - phi 9 at z1
  change cx * 0 + cy * 0 + cz * 1 = phi 0 - phi 18 at z2
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add] at e0 e1 e2 y0 y1 y2 z0 z1 z2
  exact ⟨by omega, by omega, by omega⟩
theorem CohomologySpectralExt.t3_3_harmonic_2forms_closed_coclosed_orth :
    (List.range 27).all (fun c => intBeq3 (t3CubeDivFn h2x c) 0) = true ∧
    (List.range 27).all (fun c => intBeq3 (t3CubeDivFn h2y c) 0) = true ∧
    (List.range 27).all (fun c => intBeq3 (t3CubeDivFn h2z c) 0) = true ∧
    all81 (fun e => intBeq3 (t3EdgeCodiffFn h2x e) 0) = true ∧
    all81 (fun e => intBeq3 (t3EdgeCodiffFn h2y e) 0) = true ∧
    all81 (fun e => intBeq3 (t3EdgeCodiffFn h2z e) 0) = true ∧
    (dotRange h2x h2x 81 = 27 ∧ dotRange h2y h2y 81 = 27 ∧ dotRange h2z h2z 81 = 27) ∧
    (dotRange h2x h2y 81 = 0 ∧ dotRange h2x h2z 81 = 0 ∧ dotRange h2y h2z 81 = 0) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
theorem CohomologySpectralExt.t3_3_harmonic_2forms_cohomologically_independent
    (cx cy cz : Int) (B : Nat → Int)
    (h : ∀ f, f < 81 → cx * h2x f + cy * h2y f + cz * h2z f = t3FaceCurlFn B f) :
    cx = 0 ∧ cy = 0 ∧ cz = 0 := by
  have f0 := h 0 (by decide); have f1 := h 3 (by decide); have f2 := h 6 (by decide)
  have f3 := h 9 (by decide); have f4 := h 12 (by decide); have f5 := h 15 (by decide)
  have f6 := h 18 (by decide); have f7 := h 21 (by decide); have f8 := h 24 (by decide)
  have g0 := h 27 (by decide); have g1 := h 28 (by decide); have g2 := h 29 (by decide)
  have g3 := h 36 (by decide); have g4 := h 37 (by decide); have g5 := h 38 (by decide)
  have g6 := h 45 (by decide); have g7 := h 46 (by decide); have g8 := h 47 (by decide)
  have k0 := h 54 (by decide); have k1 := h 55 (by decide); have k2 := h 56 (by decide)
  have k3 := h 57 (by decide); have k4 := h 58 (by decide); have k5 := h 59 (by decide)
  have k6 := h 60 (by decide); have k7 := h 61 (by decide); have k8 := h 62 (by decide)
  change cx*1+cy*0+cz*0 = B 27+B 57-B 36-B 54 at f0; change cx*1+cy*0+cz*0 = B 30+B 60-B 39-B 57 at f1
  change cx*1+cy*0+cz*0 = B 33+B 54-B 42-B 60 at f2; change cx*1+cy*0+cz*0 = B 36+B 66-B 45-B 63 at f3
  change cx*1+cy*0+cz*0 = B 39+B 69-B 48-B 66 at f4; change cx*1+cy*0+cz*0 = B 42+B 63-B 51-B 69 at f5
  change cx*1+cy*0+cz*0 = B 45+B 75-B 27-B 72 at f6; change cx*1+cy*0+cz*0 = B 48+B 78-B 30-B 75 at f7
  change cx*1+cy*0+cz*0 = B 51+B 72-B 33-B 78 at f8; change cx*0+cy*1+cz*0 = B 54+B 9-B 55-B 0 at g0
  change cx*0+cy*1+cz*0 = B 55+B 10-B 56-B 1 at g1; change cx*0+cy*1+cz*0 = B 56+B 11-B 54-B 2 at g2
  change cx*0+cy*1+cz*0 = B 63+B 18-B 64-B 9 at g3; change cx*0+cy*1+cz*0 = B 64+B 19-B 65-B 10 at g4
  change cx*0+cy*1+cz*0 = B 65+B 20-B 63-B 11 at g5; change cx*0+cy*1+cz*0 = B 72+B 0-B 73-B 18 at g6
  change cx*0+cy*1+cz*0 = B 73+B 1-B 74-B 19 at g7; change cx*0+cy*1+cz*0 = B 74+B 2-B 72-B 20 at g8
  change cx*0+cy*0+cz*1 = B 0+B 28-B 3-B 27 at k0; change cx*0+cy*0+cz*1 = B 1+B 29-B 4-B 28 at k1
  change cx*0+cy*0+cz*1 = B 2+B 27-B 5-B 29 at k2; change cx*0+cy*0+cz*1 = B 3+B 31-B 6-B 30 at k3
  change cx*0+cy*0+cz*1 = B 4+B 32-B 7-B 31 at k4; change cx*0+cy*0+cz*1 = B 5+B 30-B 8-B 32 at k5
  change cx*0+cy*0+cz*1 = B 6+B 34-B 0-B 33 at k6; change cx*0+cy*0+cz*1 = B 7+B 35-B 1-B 34 at k7
  change cx*0+cy*0+cz*1 = B 8+B 33-B 2-B 35 at k8
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add] at f0 f1 f2 f3 f4 f5 f6 f7 f8 g0 g1 g2 g3 g4 g5 g6 g7 g8 k0 k1 k2 k3 k4 k5 k6 k7 k8
  have hcx : cx = 0 := by clear g0 g1 g2 g3 g4 g5 g6 g7 g8 k0 k1 k2 k3 k4 k5 k6 k7 k8 h; omega
  have hcy : cy = 0 := by clear f0 f1 f2 f3 f4 f5 f6 f7 f8 k0 k1 k2 k3 k4 k5 k6 k7 k8 h; omega
  have hcz : cz = 0 := by clear f0 f1 f2 f3 f4 f5 f6 f7 f8 g0 g1 g2 g3 g4 g5 g6 g7 g8 h; omega
  exact ⟨hcx, hcy, hcz⟩
def mode1D : Nat → Int | 0 => 2 | _ => -1
def psi0 (_ : Nat) : Int := 1
def psi3 (v : Nat) : Int := mode1D (v % 3)
def psi6 (v : Nat) : Int := mode1D (v % 3) * mode1D ((v / 3) % 3)
def psi9 (v : Nat) : Int := mode1D (v % 3) * mode1D ((v / 3) % 3) * mode1D (v / 9)
theorem CohomologySpectralExt.eig0 : (List.range 27).all (fun v => intBeq3 (t3Laplacian0Fn psi0 v) 0) = true := rfl
theorem CohomologySpectralExt.eig3 : (List.range 27).all (fun v => intBeq3 (t3Laplacian0Fn psi3 v) (3*psi3 v)) = true := rfl
theorem CohomologySpectralExt.eig6 : (List.range 27).all (fun v => intBeq3 (t3Laplacian0Fn psi6 v) (6*psi6 v)) = true := rfl
theorem CohomologySpectralExt.eig9 : (List.range 27).all (fun v => intBeq3 (t3Laplacian0Fn psi9 v) (9*psi9 v)) = true := rfl
theorem CohomologySpectralExt.t3_3_laplacian0_actual_eigenvectors :
    (psi3 0 = 2 ∧ psi6 0 = 4 ∧ psi9 0 = 8) ∧
    (List.range 27).all (fun v => intBeq3 (t3Laplacian0Fn psi0 v) 0) = true ∧
    (List.range 27).all (fun v => intBeq3 (t3Laplacian0Fn psi3 v) (3 * psi3 v)) = true ∧
    (List.range 27).all (fun v => intBeq3 (t3Laplacian0Fn psi6 v) (6 * psi6 v)) = true ∧
    (List.range 27).all (fun v => intBeq3 (t3Laplacian0Fn psi9 v) (9 * psi9 v)) = true := by
  exact ⟨⟨rfl,rfl,rfl⟩, CohomologySpectralExt.eig0, CohomologySpectralExt.eig3, CohomologySpectralExt.eig6, CohomologySpectralExt.eig9⟩
def basisV (v0 v : Nat) : Int := if v == v0 then 1 else 0
def diagL2 (v : Nat) : Int := t3Laplacian0Fn (t3Laplacian0Fn (basisV v)) v
private theorem andL {a b : Bool} (h : (a && b) = true) : a = true := by cases a <;> cases b <;> first | rfl | cases h
private theorem andR {a b : Bool} (h : (a && b) = true) : b = true := by cases a <;> cases b <;> first | rfl | cases h
private theorem natBeq_eq : ∀ a b : Nat, Nat.beq a b = true → a = b | 0,0,_ => rfl | 0,_+1,h => by cases h | _+1,0,h => by cases h | a+1,b+1,h => congrArg Nat.succ (natBeq_eq a b h)
private theorem intBeq3_eq : ∀ a b : Int, intBeq3 a b = true → a = b | .ofNat a,.ofNat b,h => congrArg Int.ofNat (natBeq_eq a b h) | .ofNat _,.negSucc _,h => by cases h | .negSucc _,.ofNat _,h => by cases h | .negSucc a,.negSucc b,h => congrArg Int.negSucc (natBeq_eq a b h)
def all9b (p : Nat → Bool) (o : Nat) : Bool := p o && p (o+1) && p (o+2) && p (o+3) && p (o+4) && p (o+5) && p (o+6) && p (o+7) && p (o+8)
private theorem all9b_sum (f : Nat → Int) (o : Nat) (c : Int) (h : all9b (fun i => intBeq3 (f i) c) o = true) : (f o + f (o+1) + f (o+2)) + (f (o+3) + f (o+4) + f (o+5)) + (f (o+6) + f (o+7) + f (o+8)) = 9 * c := by
  have h8 := intBeq3_eq _ _ (andR h); have r7 := andL h; have h7 := intBeq3_eq _ _ (andR r7); have r6 := andL r7; have h6 := intBeq3_eq _ _ (andR r6); have r5 := andL r6; have h5 := intBeq3_eq _ _ (andR r5); have r4 := andL r5; have h4 := intBeq3_eq _ _ (andR r4); have r3 := andL r4; have h3 := intBeq3_eq _ _ (andR r3); have r2 := andL r3; have h2 := intBeq3_eq _ _ (andR r2); have r1 := andL r2; have h1 := intBeq3_eq _ _ (andR r1); have h0 := intBeq3_eq _ _ (andL r1); rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]; omega
theorem CohomologySpectralExt.diagL2_s0 : all9b (fun i => intBeq3 (diagL2 i) 42) 0 = true := rfl
theorem CohomologySpectralExt.diagL2_s1 : all9b (fun i => intBeq3 (diagL2 i) 42) 9 = true := rfl
theorem CohomologySpectralExt.diagL2_s2 : all9b (fun i => intBeq3 (diagL2 i) 42) 18 = true := rfl
theorem CohomologySpectralExt.t3_3_laplacian0_trace_moments : sum27 (fun v => t3Laplacian0Fn (basisV v) v) = 162 ∧ sum27 diagL2 = 1134 ∧ (1*0+6*3+12*6+8*9 = (162 : Int)) ∧ (1*0+6*9+12*36+8*81 = (1134 : Int)) := by
  have s0 := all9b_sum diagL2 0 42 CohomologySpectralExt.diagL2_s0; have s1 := all9b_sum diagL2 9 42 CohomologySpectralExt.diagL2_s1; have s2 := all9b_sum diagL2 18 42 CohomologySpectralExt.diagL2_s2
  change (diagL2 0+diagL2 1+diagL2 2)+(diagL2 3+diagL2 4+diagL2 5)+(diagL2 6+diagL2 7+diagL2 8)=378 at s0; change (diagL2 9 + diagL2 10 + diagL2 11) + (diagL2 12 + diagL2 13 + diagL2 14) + (diagL2 15 + diagL2 16 + diagL2 17) = 378 at s1; change (diagL2 18 + diagL2 19 + diagL2 20) + (diagL2 21 + diagL2 22 + diagL2 23) + (diagL2 24 + diagL2 25 + diagL2 26) = 378 at s2
  refine ⟨rfl, ?_, rfl, rfl⟩; dsimp [sum27]; omega
end HodgeVol3
