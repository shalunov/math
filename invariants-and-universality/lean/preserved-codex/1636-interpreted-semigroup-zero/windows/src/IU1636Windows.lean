import WindowLower1636

/-! An internal obstruction for arbitrary relation families of ordinal
length below θ on the same tagged ladder windows. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name EastonGround IU1632 Steps

theorem model_windows {g : IU1635.Gates theta nu} {L : Hosts.Ladder} {F : Table g.Full}
    {e : Roster} {W : Name (PosetRO (Pair F e))}
    (gch : GroundGCH) (hc : g.Closed) (hcc : g.CC) (h : Mixed.Calculation L F e W)
    (U : Ultra (PosetRO (Pair F e))) :
    Interpreted U W ∧ AllArities U ∧ UniformCatalogue U ∧ ChartedTables U ∧
    (∀ X, (∃ J, Inj J X (reals U)) ↔ ∃ J, Inj J X (card U lam)) ∧
    Equip (card U theta) (power (Quad (reals U))) ∧ ThreeCovers U ∧
    LowerPatterns (obj U (windows L)) := by
  obtain ⟨m,a,c,d,b,q,t⟩ := model_upper h U
  exact ⟨m,a,c,d,b,q,t,(missing_pattern gch hc hcc h U).lower⟩

theorem successive_windows (gch : GroundGCH) :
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
          Equip (card U theta) (power (Quad (reals U))) ∧ ThreeCovers U ∧
          LowerPatterns (obj U (windows L)) := by
  obtain ⟨a,b,c,d,f,j,l,m,n,g,L,u,v,x,y,z,r,F,e,W,h,hs,hr,ne,_⟩ := successive_upper gch
  exact ⟨a,b,c,d,f,j,l,m,n,g,L,u,v,x,y,z,r,F,e,W,h,hs,hr,ne,model_windows gch y z h⟩
end IU.Model1636.Extension
