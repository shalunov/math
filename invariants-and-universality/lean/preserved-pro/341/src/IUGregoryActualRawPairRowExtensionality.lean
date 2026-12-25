import IUGregoryActualCanonicalSharedTypedRawShape

namespace InvariantsUniversality.GregoryFragment
universe gammaPrefixExactD

/-- Extensionality identifies two genuine Kuratowski codes of
the same pair; uniqueness of components alone is not enough. -/
theorem ModelsSetPair.gammaPrefix_same_row
    {D : Type gammaPrefixExactD} {R : D→D→Prop} {p q a b : D}
    (extR : ∀ x y,(∀ z,R z x↔R z y)→x=y)
    (hp : ModelsSetPair R p a b) (hq : ModelsSetPair R q a b) : p=q := by
  obtain ⟨s,t,hs,ht,hP⟩ := hp
  obtain ⟨s',t',hs',ht',hQ⟩ := hq
  have e₁ : s=s' := extR _ _ (fun z=>(hs z).trans (hs' z).symm)
  have e₂ : t=t' := extR _ _ (fun z=>(ht z).trans (ht' z).symm)
  exact extR _ _ fun z=>(hP z).trans (by simpa only [e₁,e₂] using (hQ z).symm)

end InvariantsUniversality.GregoryFragment
