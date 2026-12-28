import PointExact1636

/-! The exact minimum for the unrestricted semigroup-with-zero guest
class at the same interpreted cardinals and on the same product. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name EastonGround IU1632 Steps

theorem model_point {g : IU1635.Gates theta nu} {L : Hosts.Ladder} {F : Table g.Full}
    {e : Roster} {W : Name (PosetRO (Pair F e))}
    (gch : GroundGCH) (hc : g.Closed) (hcc : g.CC) (h : Mixed.Calculation L F e W)
    (U : Ultra (PosetRO (Pair F e))) :
    Interpreted U W ∧ AllArities U ∧ UniformCatalogue U ∧ ChartedTables U ∧
    (∀ X, (∃ J, Inj J X (reals U)) ↔ ∃ J, Inj J X (card U lam)) ∧
    Equip (card U theta) (power (Quad (reals U))) ∧ ThreeCovers U ∧
    LowerPatterns (obj U (windows L)) ∧ ZeroExact U := by
  obtain ⟨m,a,c,d,b,q,t,l⟩ := model_windows gch hc hcc h U
  have cases := Hosts.on_product gch hc hcc h.before h.chain h.size h.model
  exact ⟨m,a,c,d,b,q,t,l,zero_exact cases m.powers⟩

theorem successive_point (gch : GroundGCH) :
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
          LowerPatterns (obj U (windows L)) ∧ ZeroExact U := by
  obtain ⟨a,b,c,d,f,j,l,m,n,g,L,u,v,x,y,z,r,F,e,W,h,hs,hr,ne,_⟩ := successive_windows gch
  exact ⟨a,b,c,d,f,j,l,m,n,g,L,u,v,x,y,z,r,F,e,W,h,hs,hr,ne,model_point gch y z h⟩
end IU.Model1636.Extension
