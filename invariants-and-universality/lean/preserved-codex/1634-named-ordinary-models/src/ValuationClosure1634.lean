import SameOrdinals1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {N H F T X Y x y : ZFSet.{u}} (Z : TransitiveZFC N)

def Recovers (N H F : ZFSet.{u}) :=
  ∀ x ∈ N, ∀ y ∈ N, pair x y ∈ F →
    (∀ u ∈ N, u ∈ y → ∃ z ∈ N, ∃ p ∈ N, p ∈ H ∧ pair z p ∈ x ∧ pair z u ∈ F) ∧
    (∀ z ∈ N, ∀ p ∈ N, p ∈ H → pair z p ∈ x → ∃ u ∈ N, u ∈ y ∧ pair z u ∈ F)

def SolvesAt (N H x F : ZFSet.{u}) := Recovers N H F ∧ ∃ y ∈ N, pair x y ∈ F

theorem recovers_join (r : ∀ F ∈ T, Recovers N H F) :
    Recovers N H (sUnion T) := by
  intro x xm y ym e
  obtain ⟨F,hf,k⟩ := mem_sUnion.mp e
  obtain ⟨a,b⟩ := r _ hf x xm y ym k
  constructor
  · intro u um i
    obtain ⟨z,zm,p,pm,h,t,s⟩ := a _ um i
    exact ⟨z,zm,p,pm,h,t,mem_sUnion.mpr ⟨F,hf,s⟩⟩
  intro z zm p pm j m
  obtain ⟨u,um,i,l⟩ := b _ zm _ pm j m
  exact ⟨u,um,i,mem_sUnion.mpr ⟨F,hf,l⟩⟩

include Z in
theorem recovers_domain (hm : H ∈ N) (xm : x ∈ N) :
    ∃ F ∈ N, Recovers N H F ∧ ∀ z ∈ N, ∀ p ∈ H, pair z p ∈ x →
      (∃ V ∈ N, SolvesAt N H z V) → ∃ y ∈ N, pair z y ∈ F := by
  have d : Defin N (More (Param N)) (fun w => SolvesAt N H w.2 w.1) := by
    unfold SolvesAt Recovers
    internal_def
  obtain ⟨Y,ym,q⟩ := Z.ordinary (Z.unions (Z.unions xm)) d
  have t := two hm hm
  let T := ZFSet.sep (Recovers N H) Y
  have tm : T ∈ N := coded Z.toSpace ym t (by
    unfold Recovers
    space_def Z.toSpace t
    all_goals first | exact input.up.up | exact input.up.up.up.up.up)
  refine ⟨_,Z.unions tm,recovers_join (fun _ i => (mem_sep.mp i).2),?_⟩
  intro z _ p _ h a
  obtain ⟨V,j,r,y,u,e⟩ := q z (child_bound h) a
  exact ⟨_,u,mem_sUnion.mpr ⟨V,mem_sep.mpr ⟨j,r⟩,e⟩⟩

include Z in
theorem recovers_add (hm : H ∈ N) (xm : x ∈ N) (fm : F ∈ N) (r : Recovers N H F)
    (f : ∀ z ∈ N, ∀ p ∈ H, pair z p ∈ x → ∃ y ∈ N, pair z y ∈ F) :
    ∃ V ∈ N, SolvesAt N H x V := by
  let d := fun u => ∃ z ∈ N, ∃ p ∈ N, p ∈ H ∧ pair z p ∈ x ∧ pair z u ∈ F
  let y := ZFSet.sep d (sUnion (sUnion F))
  have v := (two hm xm).cons fm
  have ym : y ∈ N := coded Z.toSpace (Z.unions (Z.unions fm)) v
    (by unfold d; space_def Z.toSpace v; exact input.up.up)
  refine ⟨_,insert_in Z.toSpace (Z.toSpace.pairing xm ym) fm,?_,y,ym,mem_insert _ _⟩
  intro t tm w wm m
  rcases mem_insert_iff.mp m with k|k
  · obtain ⟨rfl,rfl⟩ := pair_inj.mp k
    constructor
    · intro u _ i
      obtain ⟨z,zm,p,pm,j,a,b⟩ := (mem_sep.mp i).2
      exact ⟨z,zm,p,pm,j,a,mem_insert_iff.mpr (.inr b)⟩
    intro z zm p pm j a
    obtain ⟨u,um,b⟩ := f _ zm _ j a
    have i : u ∈ sUnion (sUnion F) := mem_sUnion.mpr ⟨({z,u} : ZFSet.{u}),
      mem_sUnion.mpr ⟨_,b,mem_pair.mpr (.inr rfl)⟩,mem_pair.mpr (.inr rfl)⟩
    exact ⟨u,um,mem_sep.mpr ⟨i,z,zm,p,pm,j,a,b⟩,mem_insert_iff.mpr (.inr b)⟩
  obtain ⟨a,b⟩ := r t tm w wm k
  constructor
  · intro u um i
    obtain ⟨z,zm,p,pm,h,t,s⟩ := a _ um i
    exact ⟨z,zm,p,pm,h,t,mem_insert_iff.mpr (.inr s)⟩
  intro z zm p pm j m
  obtain ⟨u,um,i,l⟩ := b _ zm _ pm j m
  exact ⟨u,um,i,mem_insert_iff.mpr (.inr l)⟩

end IU1634.Internal
