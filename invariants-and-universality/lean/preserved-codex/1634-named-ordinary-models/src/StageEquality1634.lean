import ResidualValues1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) (W : TransitiveZFC M) {P Q R : InternalForcing M}
  {G : Set R.Conditions} (h : IsProduct P Q R) (g : Generic R G)

include B W h g in
theorem IsProduct.iteration :
    let j := (h.project (B.axioms.basic.checkFragment R).toGroundBase g).1
    extension (secondOrder B j Q) (h.right G) = extension R G := by
  obtain ⟨j,k⟩ := h.project (B.axioms.basic.checkFragment R).toGroundBase g
  have Z := ordinary_zfc B W j
  have inc := stock_in_extension P j B.axioms.basic
  let T := inModel Q Z.toSpace inc
  have sub : extension T (h.right G) ⊆ extension R G := by
    obtain ⟨H,hm,d⟩ := filter_in_extension B k
    exact extension_minimal (P := T) (G := h.right G) (ordinary_zfc B W g)
      (h.left_models B W g) (h.right_models B W g hm) d
  change extension T (h.right G) = extension R G
  refine ZFSet.ext fun z => ⟨fun a => sub a,?_⟩
  intro a
  obtain ⟨x,xm,_,rfl⟩ := (mem_extension R G _).mp a
  obtain ⟨H,hm,d⟩ := filter_in_extension B j
  obtain ⟨V,_,r,y,ym,k⟩ := residual_exists Z hm (inc Q.carrier_mem) (inc xm)
  have e := residual_sound Z h g inc d r (inc xm) ym k
  exact (mem_extension T (h.right G) _).mpr ⟨y,ym,e.1,e.2.symm⟩

structure IsCohenEnding {K : ZFSet.{u}} (N : ZFSet.{u}) (Q : InternalForcing N)
    (G : Set Q.Conditions) (T : ZFSet.{u}) : Prop where
  actual : IsCohen N (prod K omega) omega Q
  ccc : ∀ D ∈ N, AntichainIn Q D → Below N D omega
  filter : Generic Q G
  same : extension Q G = T

include B W h g in
theorem IsProduct.cohen_ending {s K} (v : StepBound M s K)
    (a : IsCohen M (prod K omega) omega Q) :
    let j := (h.project (B.axioms.basic.checkFragment R).toGroundBase g).1
    IsCohenEnding (K := K) (extension P (h.left G)) (secondOrder B j Q)
      (h.right G) (extension R G) := by
  have j := (h.project (B.axioms.basic.checkFragment R).toGroundBase g).1
  have U := generic_space B.axioms j
  have inc := stock_in_extension P j B.axioms.basic
  have rank := (v.square B).rank Q.carrier_mem (v.cohen_size B a)
  exact ⟨cohen_absolute B U inc a (B.space.prod v.mem B.nat),
    fun _ m w => cohen_ccc_inside B U inc a rank m w,h.second_generic B g,h.iteration B W g⟩

end IU1634.Internal
