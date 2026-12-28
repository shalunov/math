import CohenRebase1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {N H C F T X Y x y : ZFSet.{u}} (Z : TransitiveZFC N)

/-- Pairs left after the first coordinate has been evaluated. -/
def Survives (N H C x z q : ZFSet.{u}) :=
  q ∈ C ∧ ∃ p ∈ N, ∃ e ∈ N, p ∈ H ∧ e = pair p q ∧ pair z e ∈ x

def ResidualEntry (N H C F x t : ZFSet.{u}) :=
  ∃ z ∈ N, ∃ q ∈ N, ∃ u ∈ N, t = pair u q ∧ pair z u ∈ F ∧ Survives N H C x z q

def Residual (N H C F : ZFSet.{u}) :=
  ∀ x ∈ N, ∀ y ∈ N, pair x y ∈ F →
    (∀ t ∈ N, t ∈ y → ResidualEntry N H C F x t) ∧
    (∀ z ∈ N, ∀ q ∈ N, Survives N H C x z q → ∃ u ∈ N, pair z u ∈ F ∧ pair u q ∈ y)

def ResidualAt (N H C x F : ZFSet.{u}) := Residual N H C F ∧ ∃ y ∈ N, pair x y ∈ F

include Z in
theorem pure_cut {f} (xm : X ∈ N) (d : Defin N (More (Param N)) (fun w => f w.1)) :
    ZFSet.sep f X ∈ N := by
  have z := Z.down Z.infinity omega_zero
  obtain ⟨v,p,a,k⟩ := defin_pure Z.toSpace z d
  obtain ⟨Y,ym,q⟩ := Z.sep xm (p.cons z) a
  suffices Y = ZFSet.sep f X by rwa [← this]
  exact ZFSet.ext fun t =>
    (q t).trans ((and_congr_right fun i => k _ z _ (Z.down xm i)).trans mem_sep.symm)

theorem residual_mono (r : Residual N H C F) (s : F ⊆ T) (xm : x ∈ N) (ym : y ∈ N)
    (m : pair x y ∈ F) :
    (∀ t ∈ N, t ∈ y → ResidualEntry N H C T x t) ∧
    (∀ z ∈ N, ∀ q ∈ N, Survives N H C x z q → ∃ u ∈ N, pair z u ∈ T ∧ pair u q ∈ y) := by
  obtain ⟨i,j⟩ := r _ xm _ ym m
  constructor
  · intro t tm k
    obtain ⟨z,zm,q,qm,u,um,e,a,b⟩ := i _ tm k
    exact ⟨z,zm,q,qm,u,um,e,s a,b⟩
  intro z zm q qm u
  obtain ⟨y,ym,a,b⟩ := j _ zm _ qm u
  exact ⟨y,ym,s a,b⟩

include Z in
theorem residual_family (hm : H ∈ N) (cm : C ∈ N) (xm : x ∈ N) :
    ∃ F ∈ N, Residual N H C F ∧ ∀ z ∈ N, ∀ q ∈ N, Survives N H C x z q →
      (∃ V ∈ N, ResidualAt N H C z V) → ∃ y ∈ N, pair z y ∈ F := by
  have d : Defin N (More (Param N)) (fun w => ResidualAt N H C w.2 w.1) := by
    unfold ResidualAt Residual ResidualEntry Survives
    internal_def
  obtain ⟨Y,ym,b⟩ := Z.ordinary (Z.unions (Z.unions xm)) d
  let T := ZFSet.sep (Residual N H C) Y
  have tm : T ∈ N := pure_cut Z ym (by
    unfold Residual ResidualEntry Survives
    internal_def)
  refine ⟨_,Z.unions tm,?_,?_⟩
  · intro t m w n s
    obtain ⟨F,u,i⟩ := mem_sUnion.mp s
    exact residual_mono (mem_sep.mp u).2 (fun _ k => mem_sUnion.mpr ⟨_,u,k⟩) m n i
  rintro z _ q _ ⟨_,_,_,_,_,_,_,k⟩ a
  obtain ⟨V,j,r,y,u,e⟩ := b z (child_bound k) a
  exact ⟨_,u,mem_sUnion.mpr ⟨V,mem_sep.mpr ⟨j,r⟩,e⟩⟩

end IU1634.Internal
