module
public import StrictNormalUnit15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module
namespace EAC.ResultI.StrictCone.Atlas15
variable {n d : ℕ}

theorem common_tori_dense_at (e:OpenPartialHomeomorph (Vec d) (Vec d)) (x:Vec d) (hx:x∈e.source) :
    x∈closure {z | Torus z ∧ Torus (e z)} := by
  let T:Set (Vec d):={z|Torus z}
  have dn:=Weighted15.dense_full_torus d
  rw [mem_closure_iff]
  intro O hO ox
  have op : IsOpen (O∩e.source) := hO.inter e.open_source
  obtain ⟨y,hT,hy⟩ := dn.exists_mem_open op ⟨x,ox,hx⟩
  let S := (O∩e.source) ∩ T
  have os : IsOpen S := op.inter (torus_isOpen d)
  have se : S⊆e.source := fun _ h=>h.1.2
  have iO:=e.isOpen_image_of_subset_source os se
  have ys:y∈S:=⟨hy,hT⟩
  obtain ⟨z,tz,⟨p,hp,rfl⟩⟩:=dn.exists_mem_open iO ⟨_,y,ys,rfl⟩
  exact ⟨p,hp.1.1,hp.2,tz⟩

theorem extend_common_tori {E:Type} [TopologicalSpace E] [T2Space E]
    (e:OpenPartialHomeomorph (Vec d) (Vec d)) (x:Vec d) (hx:x∈e.source)
    (f g:Vec d→E) (a:ContinuousAt f x) (b:ContinuousAt g x)
    (eq:∀ᶠ z in 𝓝 x,Torus z→Torus (e z)→f z=g z) : f x=g x := by
  let U := {z | Torus z ∧ Torus (e z)}
  let : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (common_tori_dense_at e x hx)
  apply tendsto_nhds_unique_of_eventuallyEq (a.tendsto.mono_left (nhdsWithin_le_nhds (s:=U))) (b.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds eq,self_mem_nhdsWithin (s:=U)] with z hz p
  exact hz p.1 p.2

/-- Zero-order axes cause no poles. This matters when the center of an
overlap is placed on an artificial coordinate hyperplane, not the
actual divisor. -/
def Live (C:Rows n d) (z:Vec d) := ∀ j,z j=0→∀i,C i j=0

theorem monomial_live (C:Rows n d) (u:Fin n→Vec d→ℂ) (z:Vec d) (live:Live C z) (i:Fin n)
    (a:AnalyticAt ℂ (u i) z) (nz:u i z≠0) :
    AnalyticAt ℂ (chartMonomial C u i) z ∧ chartMonomial C u i z≠0 := by
  constructor
  · apply a.fun_mul
    change AnalyticAt ℂ (fun y:Vec d=>∏j,y j^(C i j)) z
    apply Finset.analyticAt_fun_prod
    intro j _
    by_cases h:z j=0
    · rw [live j h i];simpa using (analyticAt_const (v:=(1:ℂ)) (x:=z) (𝕜:=ℂ))
    exact ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin d=>ℂ) j).analyticAt _).fun_zpow h
  · apply mul_ne_zero nz
    change (∏ j,z j ^ C i j) ≠ 0
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    by_cases h:z j=0
    · simp [live j h i]
    exact zpow_ne_zero _ h

end EAC.ResultI.StrictCone.Atlas15
end
