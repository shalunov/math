module
public import StrictBlowAtlas16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Toric16.Blow
open Newton EAC.ResultI.Toric16.Cauchy
variable {d:ℕ}

def NamedAt (p:Vec d) (a:Fin d→ℕ) (f:Vec d→ℂ):Prop:=
  ∃u:Vec d→ℂ,AnalyticAt ℂ u p ∧ u p≠0 ∧ f=ᶠ[𝓝 p]fun x=>monom a x*u x

theorem monom_live (a:Fin d→ℕ) {t:Vec d} (ht:Torus t):monom a t≠0:=
  Finset.prod_ne_zero_iff.mpr (fun j _=>pow_ne_zero _ (ht j))

theorem close_le {p:Vec d} {f g:Vec d→ℂ} (af:ContinuousAt f p) (ag:ContinuousAt g p) (K:Set (Vec d))
    (cl:p∈closure K) (le:∀ᶠ t in 𝓝[K] p,‖f t‖≤‖g t‖):‖f p‖≤‖g p‖:=by
  haveI : NeBot (𝓝[K] p):=mem_closure_iff_nhdsWithin_neBot.mp cl
  exact le_of_tendsto_of_tendsto (af.norm.tendsto.mono_left nhdsWithin_le_nhds)
    (ag.norm.tendsto.mono_left nhdsWithin_le_nhds) le

/-- After the central root is chosen closest, comparable exponent rows suffice
to monomialize its gap to every other root, all the way to exceptional points
in the closure of that region. No assumption that the units avoid cancellation. -/
theorem nearest_unit {p:Vec d} (v w:Vec d→ℂ) (a b:Fin d→ℕ) (fv:NamedAt p a v) (fw:NamedAt p b w)
    (ord:Sorted a b) (K:Set (Vec d)) (cl:p∈closure K) (on:∀t∈K,Torus t ∧ ‖v t‖≤‖v t+w t‖):
    ∃e,NamedAt p e (fun t=>v t+w t):=by
  classical
  obtain ⟨u,au,nu,idv⟩:=fv;obtain ⟨h,ah,nh,idw⟩:=fw
  rcases ord with le|le
  · let c (t:Vec d):=u t+monom (fun j=>b j-a j) t*h t
    have ac:AnalyticAt ℂ c p:=au.add ((monom_analytic _ _).mul ah)
    have eq:∀ᶠ t in 𝓝 p,v t+w t=monom a t*c t:=by
      filter_upwards [idv,idw] with t ev ew
      rw [ev,ew,←monom_sub le t];unfold c;ring
    have bound:‖u p‖≤‖c p‖:=by
      apply close_le au.continuousAt ac.continuousAt K cl
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds idv,mem_nhdsWithin_of_mem_nhds eq] with t kt ev e
      have g:=on t kt;have hl:=g.2;rw [e,ev,norm_mul,norm_mul] at hl
      exact le_of_mul_le_mul_left hl (norm_pos_iff.mpr (monom_live a g.1))
    exact ⟨a,c,ac,fun z=>nu (norm_le_zero_iff.mp (by simpa [z] using bound)),eq⟩
  let c (t:Vec d):=h t+monom (fun j=>a j-b j) t*u t
  have ac:AnalyticAt ℂ c p:=ah.add ((monom_analytic _ _).mul au)
  have eq:∀ᶠ t in 𝓝 p,v t+w t=monom b t*c t:=by
    filter_upwards [idv,idw] with t ev ew
    rw [ev,ew,←monom_sub le t];unfold c;ring
  have bound:‖h p‖≤‖(2:ℂ)*c p‖:=by
    apply close_le ah.continuousAt (continuousAt_const.mul ac.continuousAt) K cl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds idw,mem_nhdsWithin_of_mem_nhds eq] with t kt ew e
    have g:=on t kt
    have bnd: ‖w t‖≤‖v t+w t‖+‖v t+w t‖:=calc
      _=‖(v t+w t)-v t‖:=by congr 1;ring
      _≤‖v t+w t‖+‖v t‖:=norm_sub_le _ _
      _≤_:=add_le_add_right g.2 _
    rw [e,ew,norm_mul,norm_mul] at bnd
    change ‖h t‖≤‖(2:ℂ)*c t‖
    rw [norm_mul,Complex.norm_ofNat];apply le_of_mul_le_mul_left (a:=‖monom b t‖) _ (norm_pos_iff.mpr (monom_live b g.1));linarith
  exact ⟨b,c,ac,fun z=>nh (norm_le_zero_iff.mp (by simpa [z] using bound)),eq⟩

end EAC.ResultI.Toric16.Blow
end
