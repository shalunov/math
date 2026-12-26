import IU844Continuity
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b D H code μ r s t u f g n j x y k i d A V E P coin ε o z : M}
set_option maxHeartbeats 29000000
set_option maxRecDepth 7500

def Pays (c coin ε f V : M) : Prop :=
  ∃ A x, (∀ r, r ∈ᵐ A ↔ r ∈ᵐ c ∧ ¬ ∃ t, t ∈ᵐ V ∧ App f r t) ∧
    App coin A x ∧ Sub ε x

def Passes (w c D H code μ o P coin ε r j : M) : Prop :=
  j ∈ᵐ w ∧ ∃ f, Decoder w c D code μ r f ∧
    ∀ k V, k ∈ᵐ j → V ∈ᵐ P → Name w c H code o k V → Pays c coin ε f V

def Feasible (w c D H code μ o P coin ε : M) : Prop :=
  ∀ j, j ∈ᵐ w → ∃ r, r ∈ᵐ c ∧ Passes w c D H code μ o P coin ε r j

theorem FO.pays (c coin ε : M) : Internal₂ (Pays c coin ε) := by
  intro α f v hf hv
  unfold Pays Sub
  inside

theorem FO.passes (w c D H code μ o P coin ε : M) :
    Internal₂ (Passes w c D H code μ o P coin ε) := by
  intro α r j hr hj
  unfold Passes
  repeat' first | apply FO.decoder | apply FO.name | apply FO.pays | in_step

theorem Pays.transfer (p : Pays c coin ε f V) (mf : Maps f c c)
    (mg : Maps g c c) (un : UniformAt c V n)
    (eq : ∀ t x y, App f t x → App g t y → PrefixEq x y n) :
    Pays c coin ε g V := by
  obtain ⟨A,v,hA,av,sub⟩ := p
  refine ⟨A,v,?_,av,sub⟩
  intro t
  rw [hA t]
  refine and_congr_right fun tc => not_congr ?_
  obtain ⟨x,fx⟩ := mf.1.total tc
  obtain ⟨y,gy⟩ := mg.1.total tc
  have xc := mf.2 t x tc fx
  have yc := mg.2 t y tc gy
  have e := eq t x y fx gy
  constructor
  · rintro ⟨u,uv,fu⟩
    obtain rfl := mf.1.unique fx fu
    exact ⟨y,un x y xc yc e uv,gy⟩
  · rintro ⟨u,uv,gu⟩
    obtain rfl := mg.1.unique gy gu
    exact ⟨x,un y x yc xc e.symm uv,fx⟩

theorem Reader.compactPrice (a : Reader w c b D H code μ)
    (fair : Fair w c coin) (ez : EmptySet z) (so : Succ z o)
    (cl : ∀ V, V ∈ᵐ P → Clopen w c V)
    (all : Feasible w c D H code μ o P coin ε) : ∃ ρ, Charges w c ε P ρ := by
  by_contra no
  obtain ⟨E,bor,law⟩ := fair.1.1
  have hc : Cantor w c := ⟨b,a.tb,a.cb⟩
  have lb : LocallyBounded w c (Passes w c D H code μ o P coin ε) := by
    intro r rc
    obtain ⟨f,df⟩ := a.decoder rc
    have bad : ∃ V, V ∈ᵐ P ∧ ¬ Pays c coin ε f V := by
      by_contra good
      have p : SamplesPrice c coin f P ε := fun V h =>
        Classical.byContradiction (fun b => good ⟨V,h,b⟩)
      exact no (p.charges a.zf bor law fair.1.2 (a.measurable bor rc df) cl)
    obtain ⟨V,vp,fail⟩ := bad
    have cv := cl V vp
    obtain ⟨n,nw,un⟩ := cv.uniform a.zf a.hw hc
    obtain ⟨k,kw,name⟩ := cv.number a.zf a.hw hc fair a.hh a.mc a.inj ez so
    obtain ⟨l,sl,lw⟩ := a.hw.1.2 k kw
    obtain ⟨d,dw,cont⟩ := a.continuous nw
    refine ⟨d,l,dw,lw,?_⟩
    rintro s j _ rs ⟨jw,g,dg,pay⟩
    rcases a.zf.trichotomy a.hw jw kw with h|h|h
    · exact sl.sub j h
    · exact h.symm ▸ sl.mem
    · exact absurd ((pay k V h vp name).transfer dg.1 df.1 un
        (fun t _ _ gt ft => (cont _ _ _ _ t t _ _ rc df dg ft gt rs (.refl _ _)).symm)) fail
  obtain ⟨j,jw,bd⟩ := lb.uniform a.zf a.hw hc (FO.passes w c D H code μ o P coin ε)
  obtain ⟨r,rc,pass⟩ := all j jw
  exact a.zf.not_mem_self j (bd r j rc pass)

end IU844
