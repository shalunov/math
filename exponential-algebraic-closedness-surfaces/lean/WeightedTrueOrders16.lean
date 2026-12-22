module
public import WeightedActualOrders16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Phase15 EAC.ResultI.StrictCone EAC.ResultI.StrictCone.Freeze15
namespace Raw16
variable {p n b N:ℕ}
theorem weighted_original_orders {V:Set (Point n)}(sf:Surface V)(w:WeightedContact V)(base:w.onBase)
    (v:Fin 2→ℝ)(inside:imagCenter v∈w.O)(np:0<N)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)
    (F:Fin 2→MvPolynomial (Vars p 3 n b) ℂ)(G:MvPolynomial (Vars p 3 n b) ℂ):
    ∀ᶠu in 𝓝 v,∃ᶠs in 𝓝 u,∃O∈𝓝 (Freeze15.center s),IsOpen O ∧ ∃B:ℕ,
      OrderBoundOn B (jointPhysical w) N H c a F G (O∩{z|z 0≠0}):=by
  filter_upwards [physical_code_near sf w base v inside] with u hu
  apply hu.mono;intro s hs
  obtain ⟨A,ac,hit⟩:=hs.2
  obtain ⟨O,sub,op,ctr⟩:=_root_.mem_nhds_iff.mp hit
  exact ⟨O,op.mem_nhds ctr,op,order_on_chart A ac _ _ (fun z hz=>sub hz.1 hz.2) np H c a F G⟩
end Raw16
end EACJensen16
end
