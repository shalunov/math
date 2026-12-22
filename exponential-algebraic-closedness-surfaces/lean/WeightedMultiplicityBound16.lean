module
public import WeightedGenericPerturb16
public import NativeChartInput14
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

open EAC.ResultI.Count.HP
variable {A I:Type} [Fintype I]
/-- One generic value splits every ramified chart simultaneously, on arbitrary disjoint
punctured branches, not just regular centers of the original reduced curve. -/
theorem bound_orders {m:I→ℕ}(pos:∀i,0<m i)(f:I→ℂ→ℂ)(c:I→ℂ)
    (an:∀i,AnalyticAt ℂ (f i) (c i))(ord:∀i,analyticOrderAt (f i) (c i)=(m i:ℕ∞))
    (U:I→Set ℂ)(op:∀i,U i∈𝓝 (c i))(q:I→ℂ→A)
    (sep:∀i j,∀z∈U i,∀w∈U j,f i z≠0→f j w≠0→q i z=q j w→i=j ∧ z=w)
    (R:ℂ→A→Prop)(incl:∀i,∀z∈U i,f i z≠0→deriv (f i) z≠0→R (f i z) (q i z))
    (B:ℕ)(bound:∀ᶠv in 𝓝[≠] (0:ℂ),Size (R v) B):∑i,m i≤B:=by
  classical
  have each:=Filter.eventually_all.mpr (fun i=>split_zero (an i) (pos i) (ord i) (op i))
  obtain ⟨v,h,fin,nv⟩:=(each.and (bound.and self_mem_nhdsWithin)).exists
  choose s ss using h
  have vn:v≠0:=nv
  let Q (p:Σi,Fin (m i)):=q p.1 (s p.1 p.2)
  have inj:Function.Injective Q:=by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    obtain ⟨eqi,eqz⟩:=sep i j _ (ss i x).1 _ (ss j y).1 ((ss i x).2.1.trans_ne vn) ((ss j y).2.1.trans_ne vn) eq
    subst j;exact congrArg (Sigma.mk i) ((s i).injective eqz)
  let L:=Finset.univ.image Q
  have hd:L.card≤B:=fin L (by intro x hx;obtain ⟨⟨i,j⟩,_,rfl⟩:=Finset.mem_image.mp hx
                              have h:=ss i j;rw [←h.2.1];exact incl i _ h.1 (h.2.1.trans_ne vn) h.2.2)
  simpa [L,Finset.card_image_of_injective _ inj,Fintype.card_sigma] using hd
end EACJensen16
end
