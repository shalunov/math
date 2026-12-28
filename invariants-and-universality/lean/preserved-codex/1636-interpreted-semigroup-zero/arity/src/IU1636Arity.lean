import AritySmall1636

/-! Same-product extension of the interpreted arithmetic and Fσ result.
Uniform measured table operations, not yet multilinear group hosts. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name EastonGround IU1632 IU1633 IU1633.Names Steps

def UniformCatalogue {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A) :=
  ∃ P C Q : Obj U, PositiveArities P ∧ Surj Q P C ∧ Listed C ∧
    (∀ i c, Edge Q i c → UniformOperation i c) ∧
    ∀ S a, Arr a S P → ∃ d, Arr d S C ∧ ∀ s i c,
      Edge a s i → Edge d s c → UniformOperation i c

theorem model_catalogue {g : IU1635.Gates theta nu} {L : Hosts.Ladder} {F : Table g.Full}
    {e : Roster} {W : Name (PosetRO (Pair F e))} (h : Mixed.Calculation L F e W)
    (U : Ultra (PosetRO (Pair F e))) :
    Interpreted U W ∧ AllArities U ∧ UniformCatalogue U := by
  obtain ⟨model,ar⟩ := interpreted_arities h U
  obtain ⟨P,C,Q,p,q,c,m,k⟩ := catalogue h.model.test U
  refine ⟨model,ar,P,C,Q,p,q,c,fun i z e => (m i z e).uniform model.powers.2.1,?_⟩
  intro S a ha
  obtain ⟨d,hd,r⟩ := k S a ha
  exact ⟨d,hd,fun s i z b f => (r s i z b f).uniform model.powers.2.1⟩

theorem successive_catalogue (gch : GroundGCH) :
    nu = ℵ_ 1 ∧ lam = ℵ_ 2 ∧ theta = ℵ_ 3 ∧
    nu.IsRegular ∧ lam.IsRegular ∧ theta.IsRegular ∧
    Cardinal.continuum = nu ∧ lam ^ ℵ₀ = lam ∧ theta ^ lam = theta ∧
    ∃ (g : IU1635.Gates theta nu) (L : Hosts.Ladder),
      Nonempty g.Full ∧ g.Signed ∧ g.Size ∧ g.Closed ∧ g.CC ∧
      IU1635.Universal g.Full (Order.succ nu) g.host ∧
      ∃ (F : Table g.Full) (e : Roster) (W : Name (PosetRO (Pair F e))),
        Mixed.Calculation L F e W ∧ Integral.Short (PosetRO (Pair F e)) ∧ Integral.Realized W ∧
        Nonempty (Ultra (PosetRO (Pair F e))) ∧
        ∀ U : Ultra (PosetRO (Pair F e)), Interpreted U W ∧ AllArities U ∧ UniformCatalogue U := by
  obtain ⟨a,b,c,d,f,j,l,m,n,g,L,u,v,x,y,z,r,F,e,W,h,hs,hr,ne,_⟩ := successive_extension gch
  exact ⟨a,b,c,d,f,j,l,m,n,g,L,u,v,x,y,z,r,F,e,W,h,hs,hr,ne,model_catalogue h⟩
end IU.Model1636.Extension
