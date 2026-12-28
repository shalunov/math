import ChartFamilies1636

/-! Finite and countable standard Borel presentations and simultaneous
table operations on the same interpreted product. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name EastonGround IU1632 Steps

def ChartedTables {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A) :=
  (∀ X, FunctionSet X (omega U) (reals U) → ∃ G H, Presentation (omega U) X G H) ∧
  (∀ n ∈ omega U, ∀ X, FunctionSet X (adj n n) (reals U) →
    ∃ G H, Presentation (adj n n) X G H) ∧
  ∃ P C Q : Obj U, PositiveArities P ∧ Surj Q P C ∧ Listed C ∧
    (∀ i c, Edge Q i c → UniformOperation i c) ∧
    ∀ S a, Arr a S P → ∃ d, Arr d S C ∧
      (∀ s i c, Edge a s i → Edge d s c → UniformOperation i c) ∧
      ChartFamily S a d ∧ FactorsTogether S a d

theorem charted_tables {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
    (h : UniformCatalogue U) : ChartedTables U := by
  obtain ⟨P,C,Q,p,q,c,u,t⟩ := h
  refine ⟨fun _ x => presentation x (infinite_numbering U),
    fun n hn _ x => presentation x (finite_numbering U n hn),P,C,Q,p,q,c,u,?_⟩
  intro S a ha
  obtain ⟨d,b,f⟩ := t S a ha
  exact ⟨d,b,f,internal_charts p ha b f,internal_labels ha b f⟩

theorem model_charts {g : IU1635.Gates theta nu} {L : Hosts.Ladder} {F : Table g.Full}
    {e : Roster} {W : Name (PosetRO (Pair F e))} (h : Mixed.Calculation L F e W)
    (U : Ultra (PosetRO (Pair F e))) :
    Interpreted U W ∧ AllArities U ∧ UniformCatalogue U ∧ ChartedTables U := by
  obtain ⟨m,a,c⟩ := model_catalogue h U
  exact ⟨m,a,c,charted_tables c⟩

theorem successive_charts (gch : GroundGCH) :
    nu = ℵ_ 1 ∧ lam = ℵ_ 2 ∧ theta = ℵ_ 3 ∧
    nu.IsRegular ∧ lam.IsRegular ∧ theta.IsRegular ∧
    Cardinal.continuum = nu ∧ lam ^ ℵ₀ = lam ∧ theta ^ lam = theta ∧
    ∃ (g : IU1635.Gates theta nu) (L : Hosts.Ladder),
      Nonempty g.Full ∧ g.Signed ∧ g.Size ∧ g.Closed ∧ g.CC ∧
      IU1635.Universal g.Full (Order.succ nu) g.host ∧
      ∃ (F : Table g.Full) (e : Roster) (W : Name (PosetRO (Pair F e))),
        Mixed.Calculation L F e W ∧ Integral.Short (PosetRO (Pair F e)) ∧ Integral.Realized W ∧
        Nonempty (Ultra (PosetRO (Pair F e))) ∧
        ∀ U : Ultra (PosetRO (Pair F e)), Interpreted U W ∧ AllArities U ∧ UniformCatalogue U ∧ ChartedTables U := by
  obtain ⟨a,b,c,d,f,j,l,m,n,g,L,u,v,x,y,z,r,F,e,W,h,hs,hr,ne,_⟩ := successive_catalogue gch
  exact ⟨a,b,c,d,f,j,l,m,n,g,L,u,v,x,y,z,r,F,e,W,h,hs,hr,ne,model_charts h⟩
end IU.Model1636.Extension
