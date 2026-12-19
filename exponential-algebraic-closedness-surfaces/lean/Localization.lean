module
public import FunctionCurve
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

open MvPolynomial
variable {K X : Type} [Field K] [Algebra ℂ K] [TopologicalSpace X] {n : ℕ}
  {V : Set (Point n)} {q : (Point n → ℂ) →ₐ[ℂ] K}

namespace FunctionCurve
variable (M : FunctionCurve X (functionField q) (addValue q))

def point (M : FunctionCurve X (functionField q) (addValue q)) (b : X) : Vec n :=
  fun i => M.ev (addValue q i) b

theorem specialize (a : X) (P : MvPolynomial (Coord n) ℂ) :
    M.atGerm a (aeval (liftCoord q) P) =
      ↑(fun b (y : Vec n) => eval (coords (M.point b,y)) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,IsScalarTower.algebraMap_apply ℂ (functionField q) (fiberRing q)]
    change eval₂Hom _ _ (C _) = _
    rw [eval₂Hom_C]
    apply Germ.coe_eq.mpr
    filter_upwards [M.const a c] with b hb
    exact funext fun y => hb.trans (eval_C _).symm
  | add p r hp hr =>
    rw [map_add,map_add,hp,hr,← Germ.coe_add]
    simp only [map_add]
    rfl
  | mul_X p i hp =>
    have hX : M.atGerm a (liftCoord q i) =
        ↑(fun b (y : Vec n) => coords (M.point b,y) i) := by
      unfold atGerm
      cases i with
      | inl j => exact eval₂Hom_C (M.lift n a) (Y a) (addValue q j)
      | inr j => exact eval₂_X (M.lift n a) (Y a) j
    rw [map_mul,map_mul,hp,aeval_X,hX,← Germ.coe_mul]
    simp only [map_mul,eval_X]
    rfl

theorem vanish (a : X) {F : fiberRing q} {P : MvPolynomial (Coord n) ℂ}
    (hd : F ∣ aeval (liftCoord q) P) :
    ∀ᶠ b in 𝓝[≠] a, ∀ y : Vec n, M.value b F y = 0 → eval (coords (M.point b,y)) P = 0 := by
  obtain ⟨G,he⟩ := hd
  have h := M.specialize a P
  rw [he,map_mul,M.atGerm_eq,M.atGerm_eq,← Germ.coe_mul] at h
  filter_upwards [Germ.coe_eq.mp h] with b hb
  intro y hy
  have hh := congrFun hb y
  simp only [Pi.mul_apply,hy,zero_mul] at hh
  exact hh.symm

theorem localize (a : X) (hc : ClosedG V) (hq : Generic V q) {F : fiberRing q}
    (hF : ∀ G, fiberEval q G = 0 ↔ F ∣ G) :
    ∀ᶠ b in 𝓝[≠] a, ∀ y : Vec n, Torus y → M.value b F y = 0 → (M.point b,y) ∈ V := by
  let z := fun i => q (fun p => coords p i)
  let J := RingHom.ker (aeval z : MvPolynomial (Coord n) ℂ →ₐ[ℂ] K)
  obtain ⟨s,hs⟩ := Ideal.fg_of_isNoetherianRing J
  have hfinite : ∀ᶠ b in 𝓝[≠] a, ∀ P ∈ s, ∀ y : Vec n, M.value b F y = 0 →
      eval (coords (M.point b,y)) P = 0 := by
    rw [s.eventually_all]
    intro P hP
    apply M.vanish
    apply (hF _).mp
    simp only [comp_aeval_apply,eval_lift]
    change P ∈ J
    rw [← hs]
    exact Ideal.subset_span hP
  filter_upwards [hfinite] with b hb
  intro y hy he
  apply hc.2 _ hy
  intro f hf h
  obtain ⟨P,hP⟩ := as_polynomial hf
  simp_rw [hP] at h ⊢
  have hzero := hq.1 _ h
  rw [q_eval] at hzero
  have hin : J ≤ RingHom.ker (eval (coords (M.point b,y))) := by
    rw [← hs]
    exact Ideal.span_le.mpr fun Q hQ => hb Q hQ y he
  exact hin (show P ∈ J from hzero)
end FunctionCurve
end EAC.ResultI
end
