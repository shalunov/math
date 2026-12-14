module
public import Steiner.NoRadicals
public import Steiner.RepCramer

@[expose] public section

namespace Steiner.Density
open Polynomial Elim
noncomputable section

lemma natural {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (i j k h m n d x : K) :
    φ (eliminant i j k h m n d x) =
      eliminant (φ i) (φ j) (φ k) (φ h) (φ m) (φ n) (φ d) (φ x) := by
  simp [eliminant,tail,g₀,g₁,g₂,A,B,map_ofNat]

def poly (v : Fin 6 → ℤ) (d : ℤ) : ℤ[X] :=
  eliminant (C (v 0)) (C (v 1)) (C (v 2)) (C (v 3)) (C (v 4))
    (C (v 5)) (C (288*d)) X

set_option maxHeartbeats 800000 in
lemma degree (v : Fin 6 → ℤ) (d : ℤ) : (poly v d).natDegree ≤ 8 := by
  have ci (i : Fin 6) : (C (v i)).natDegree ≤ 0 := by simp
  have cd : (C (288*d)).natDegree ≤ 0 := (natDegree_C _).le
  have c2 : (2:ℤ[X]).natDegree ≤ 0 := by simp
  have cx : (X:ℤ[X]).natDegree ≤ 1 := by simp
  have c1 : (1:ℤ[X]).natDegree ≤ 0 := by simp
  have ca : (A (C (v 0)) (C (288*d)) X).natDegree ≤ 2 :=
    natDegree_add_le_of_le (natDegree_mul_le_of_le (ci 0) (natDegree_pow_le_of_le 2 cx))
      (natDegree_mul_le_of_le cd (natDegree_sub_le_of_le cx c1))
  have cb (i : Fin 6) : (B (C (v i)) (C (288*d)) X).natDegree ≤ 1 :=
    natDegree_add_le_of_le (natDegree_mul_le_of_le (ci i) cx) cd
  have cv := natDegree_mul_le_of_le (natDegree_neg_le_of_le (ci 4)) cx
  have cw := natDegree_mul_le_of_le (ci 3) cx
  have ct := natDegree_add_le_of_le (natDegree_mul_le_of_le c2 ca) cd
  have cg₂ := natDegree_add_le_of_le (natDegree_add_le_of_le
    (natDegree_mul_le_of_le (ci 2) (natDegree_pow_le_of_le 2 cw))
    (natDegree_mul_le_of_le (natDegree_mul_le_of_le (cb 4) (ci 5)) cw))
    (natDegree_mul_le_of_le ca (natDegree_pow_le_of_le 2 (ci 5)))
  have cg₁ := natDegree_add_le_of_le (natDegree_add_le_of_le
    (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le c2 (ci 2)) cw) ct)
    (natDegree_mul_le_of_le (cb 4) (natDegree_add_le_of_le
      (natDegree_mul_le_of_le (ci 5) ct) (natDegree_mul_le_of_le cv cw))))
    (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le c2 ca) (ci 5)) cv)
  have cg₀ := natDegree_add_le_of_le (natDegree_add_le_of_le
    (natDegree_mul_le_of_le (ci 2) (natDegree_pow_le_of_le 2 ct))
    (natDegree_mul_le_of_le (natDegree_mul_le_of_le (cb 4) cv) ct))
    (natDegree_mul_le_of_le ca (natDegree_pow_le_of_le 2 cv))
  have cr := natDegree_sub_le_of_le (natDegree_mul_le_of_le (ci 1) cg₁)
    (natDegree_mul_le_of_le (cb 3) cg₂)
  have cs := natDegree_sub_le_of_le (natDegree_mul_le_of_le (ci 1) cg₀)
    (natDegree_mul_le_of_le ca cg₂)
  exact natDegree_add_le_of_le (natDegree_sub_le_of_le
    (natDegree_mul_le_of_le (ci 1) (natDegree_pow_le_of_le 2 cs))
    (natDegree_mul_le_of_le (natDegree_mul_le_of_le (cb 3) cr) cs))
    (natDegree_mul_le_of_le ca (natDegree_pow_le_of_le 2 cr))

def resid : Fin 6 → R := ![2125,2125,2125,-1158,1208,3912]

theorem specializes {v : Fin 6 → ℤ} {d : ℤ} (hd : (d:R) = 1)
    (hv : ∀ i, (v i:R) = resid i) : (poly v d).map (algebraMap ℤ R) = octic X := by
  change mapRingHom (algebraMap ℤ R) (poly v d) = octic X
  unfold poly
  rw [natural]
  have he (j : Fin 6) : algebraMap ℤ R (v j) = resid j := hv j
  have hh : algebraMap ℤ R d = 1 := hd
  have hd' : algebraMap ℤ R (288*d) = 288 := by rw [map_mul,hh,map_ofNat,mul_one]
  simp only [coe_mapRingHom,Polynomial.map_C,Polynomial.map_X,he,hd']
  simp [resid,map_ofNat,Elim.expand]

lemma narrower {p : ℕ} (hp : p ∣ 209) {f : ℤ[X]}
    (h : f.map (algebraMap ℤ R) = octic X) :
    f.map (algebraMap ℤ (ZMod p)) = octic X := by
  let φ := ZMod.castHom hp (ZMod p)
  rw [Subsingleton.elim (algebraMap ℤ (ZMod p)) (φ.comp (algebraMap ℤ R)),
    ← Polynomial.map_map,h,Arithmetic.octic_map]

theorem certified {v : Fin 6 → ℤ} {d : ℤ} (hd : (d:R) = 1)
    (hv : ∀ i, (v i:R) = resid i) : Arithmetic.Certificate (poly v d) :=
  ⟨degree _ _,narrower (by decide) (specializes hd hv),narrower (by decide) (specializes hd hv)⟩

lemma evalPoly (v : Fin 6 → ℤ) (d : ℤ) (x : ℝ) :
    aeval x (poly v d) = eliminant (v 0:ℝ) (v 1) (v 2) (v 3) (v 4) (v 5) (288*d) x := by
  change (aeval x).toRingHom (poly v d) = _
  unfold poly
  rw [natural]
  simp [map_ofNat]

theorem nonradical {a : Fin 6 → ℝ} (h : ∀ j, Rep (a j) (resid j))
    {x y z : ℝ} (e : E (a 0) (a 1) (a 3) 288 x y = 0)
    (f : E (a 0) (a 2) (a 4) 288 x z = 0)
    (g : E (a 1) (a 2) (a 5) 288 y z = 0) :
    (x:ℂ) ∉ solvableByRad ℚ ℂ := by
  obtain ⟨d,v,hd,hv,hc⟩ := commonDen a resid h
  have ee : aeval x (poly v d) = 0 := by
    rw [evalPoly]
    simp only [← hc]
    apply eliminate (y:=y) (z:=z)
    · unfold E at *
      linear_combination (d:ℝ)*e
    · unfold E at *
      linear_combination (d:ℝ)*f
    unfold E at *
    linear_combination (d:ℝ)*g
  apply (certified hd hv).noRadicalRoot
  let φ := IsScalarTower.toAlgHom ℤ ℝ ℂ
  change aeval (φ x) (poly v d) = 0
  rw [aeval_algHom_apply,ee,map_zero]

end
end Steiner.Density
