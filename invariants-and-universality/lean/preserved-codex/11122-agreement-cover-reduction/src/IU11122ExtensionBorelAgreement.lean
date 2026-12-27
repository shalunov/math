import IU11122FullGraphCondition

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

/-- No externally supplied condition, family of names, agreement
witnesses, or measurable extension of a ground map. The null-hull
conclusion refers to the ground probability only. -/
theorem extension_borel_agreement {Ξ : V.obj} {Y δ' f' : (𝓔).obj}
    (hs : ∀ y, V.mem y S ↔ SignedCut V y) (rb : Rays V S β)
    (pr : Probability V.toSets S β ν) (agree : AgreementFor V S β ν)
    (mz : V.Map z k S) (iz : V.InjOn z k)
    (zs : V.sub Ξ S) (null : UniversallyNullOn V S β Ξ)
    (range : ∀ i, V.mem i k → V.mem (V.app z i) Ξ)
    (hy : ∀ y, (𝓔).mem y Y ↔ SignedCut 𝓔 y) (ry : Rays 𝓔 Y δ')
    (mf : (𝓔).Map f' Y Y) :
    ∃ A, V.sub A S ∧ NoNullHull V β ν A ∧ (𝓔).sub (ι A) Y ∧
      ∃ g', Meas (𝓔).toSets Y δ' Y δ' g' ∧
        ∀ y, (𝓔).mem y (ι A) → (𝓔).app g' y = (𝓔).app f' y := by
  obtain ⟨τ,p,eq,gp,hp,tot⟩ := full_graph_condition P gen hy mf
  obtain ⟨A,sub,pos,all⟩ := agreement_readback fair P hp tot hs rb pr agree mz iz zs null range
  obtain ⟨g',mg,sub',hit⟩ := all gen gp Y δ' hy ry
  rw [eq] at hit
  exact ⟨A,sub,pos,sub',g',mg,hit⟩

end
end IU11122
