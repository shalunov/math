module
public import WeightedContactSeparator15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15
variable {d n:ℕ}

/-- An actual continuous family mapping into a regular projection frame
is trapped in one germ after matching its center. No global smoothness
of the variety or stronger full-rank projection is involved. -/
theorem FiberFrame.follow {S:Set (Vec n)} {π:Vec n→Vec d} {v:Vec d} (F:FiberFrame S π v)
    {u:Vec d} (g:Vec d→Vec n) (cg:ContinuousAt g u) (mem:∀ᶠw in 𝓝 u,g w∈S)
    (φ:Vec d→Vec d) (cφ:ContinuousAt φ u) (φu:φ u=v) (sq:∀ᶠw in 𝓝 u,π (g w)=φ w):
    ∃h:F.J,F.g h ∘ φ=ᶠ[𝓝 u]g:=by
  have cm:g u∈S∩π ⁻¹' {v}:=⟨mem.self_of_nhds,sq.self_of_nhds.trans φu⟩
  rw [F.good.self_of_nhds.2.2] at cm;obtain ⟨h,hit⟩:=cm
  change F.g h v=g u at hit
  have tr:Tendsto φ (𝓝 u) (𝓝 v):=φu ▸ cφ.tendsto
  have cont (i:F.J):ContinuousAt (F.g i ∘ φ) u := by
    apply ContinuousAt.comp;exact φu ▸ (F.good.self_of_nhds.1 i).continuousAt;exact cφ
  have sep (i:F.J):∀ᶠw in 𝓝 u,F.g i (φ w)=g w→i=h:=by
    by_cases eq:i=h
    · exact .of_forall fun _ _=>eq
    have ne:(F.g i ∘ φ) u≠g u:=by rw [Function.comp_apply,φu,←hit];exact fun e=>eq (F.good.self_of_nhds.2.1 e)
    exact (((cont i).sub cg).eventually_ne (sub_ne_zero.mpr ne)).mono (fun w hz q=>False.elim (hz (sub_eq_zero.mpr q)))
  refine ⟨h,?_⟩
  filter_upwards [tr.eventually F.good,mem,sq,eventually_all.mpr sep] with w fr inside hπ uniq
  have wx:g w∈S∩π ⁻¹' {φ w}:=⟨inside,hπ⟩
  rw [fr.2.2] at wx;obtain ⟨i,q⟩:=wx
  exact (congrArg (fun j=>F.g j (φ w)) (uniq i q)).symm.trans q

/-- Change of polynomial base at an actual common sheet. The two
analytic maps are local inverses in this direction, irrespective of any
other sheets or exceptional fibers elsewhere. -/
theorem frame_rebase {S:Set (Vec n)} (P Q:Fin d→Normal14.BP n)
    (u:Vec d) (g:Vec d→Vec n) (ag:AnalyticAt ℂ g u)
    (inc:∀ᶠ w in 𝓝 u,g w∈S ∧ (fun i=>eval (g w) (P i))=w)
    (F:FiberFrame S (fun z i=>eval z (Q i)) (fun i=>eval (g u) (Q i))):
    let φ:=fun w=>fun i=>eval (g w) (Q i)
    ∃h:F.J,F.g h ∘ φ=ᶠ[𝓝 u]g ∧ projected P (F.g h) ∘ φ=ᶠ[𝓝 u]id ∧ AnalyticAt ℂ φ u:=by
  intro φ
  have aφ:AnalyticAt ℂ φ u:=AnalyticAt.pi fun i=>(StrictCone.polynomial_analytic (Q i) _).comp ag
  obtain ⟨h,hh⟩:=F.follow g ag.continuousAt (inc.mono fun _ hv=>hv.1) φ aφ.continuousAt rfl (.of_forall fun _=>rfl)
  refine ⟨h,hh,?_,aφ⟩
  filter_upwards [inc,hh] with w hw eq
  change (fun i=>eval (F.g h (φ w)) (P i))=w
  rw [show F.g h (φ w)=g w from eq];exact hw.2
end EAC.ResultI.Weighted15
end
