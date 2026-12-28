import CostFull1636

/-! The counting half of the external minimum in the interpreted
extension. The three families have actual ordinal domain θ. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name EastonGround IU1632 Steps

theorem small_iff {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
    (a : Arithmetic U) (X : Obj U) :
    (∃ J, Inj J X (reals U)) ↔ ∃ J, Inj J X (card U lam) :=
  ⟨fun ⟨_,j⟩ => reindex a.2.1 j,fun ⟨_,j⟩ => reindex (equip_symm U a.2.1) j⟩

theorem model_upper {g : IU1635.Gates theta nu} {L : Hosts.Ladder} {F : Table g.Full}
    {e : Roster} {W : Name (PosetRO (Pair F e))} (h : Mixed.Calculation L F e W)
    (U : Ultra (PosetRO (Pair F e))) :
    Interpreted U W ∧ AllArities U ∧ UniformCatalogue U ∧ ChartedTables U ∧
    (∀ X, (∃ J, Inj J X (reals U)) ↔ ∃ J, Inj J X (card U lam)) ∧
    Equip (card U theta) (power (Quad (reals U))) ∧ ThreeCovers U := by
  obtain ⟨m,a,c,d⟩ := model_charts h U
  exact ⟨m,a,c,d,small_iff m.powers,real_records m.powers,three_covers m.powers⟩

theorem successive_upper (gch : GroundGCH) :
    nu = ℵ_ 1 ∧ lam = ℵ_ 2 ∧ theta = ℵ_ 3 ∧
    nu.IsRegular ∧ lam.IsRegular ∧ theta.IsRegular ∧
    Cardinal.continuum = nu ∧ lam ^ ℵ₀ = lam ∧ theta ^ lam = theta ∧
    ∃ (g : IU1635.Gates theta nu) (L : Hosts.Ladder),
      Nonempty g.Full ∧ g.Signed ∧ g.Size ∧ g.Closed ∧ g.CC ∧
      IU1635.Universal g.Full (Order.succ nu) g.host ∧
      ∃ (F : Table g.Full) (e : Roster) (W : Name (PosetRO (Pair F e))),
        Mixed.Calculation L F e W ∧ Integral.Short (PosetRO (Pair F e)) ∧ Integral.Realized W ∧
        Nonempty (Ultra (PosetRO (Pair F e))) ∧
        ∀ U : Ultra (PosetRO (Pair F e)), Interpreted U W ∧ AllArities U ∧ UniformCatalogue U ∧ ChartedTables U ∧
          (∀ X, (∃ J, Inj J X (reals U)) ↔ ∃ J, Inj J X (card U lam)) ∧
          Equip (card U theta) (power (Quad (reals U))) ∧ ThreeCovers U := by
  obtain ⟨a,b,c,d,f,j,l,m,n,g,L,u,v,x,y,z,r,F,e,W,h,hs,hr,ne,_⟩ := successive_charts gch
  exact ⟨a,b,c,d,f,j,l,m,n,g,L,u,v,x,y,z,r,F,e,W,h,hs,hr,ne,model_upper h⟩
end IU.Model1636.Extension
