import IU11122SymbolComposition

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b μ S β g f p P T L F n E H K Z : V.obj}
variable {k z J W A π Q B ρ N O d α I R Y G M : V.obj}

/-- A common roster of measurable coordinates on X. The projection
witnesses include the signed-zero fallback and chart readback on all X.
The last field compares the compositions with the original rows on E. -/
structure AgreedSymbols (V : ZFCModel.{0}) (X b S β Q π ρ R Y M N K g E L F : V.obj) : Prop where
  space : ∀ f, V.mem f L ↔ V.Map f X S
  roster : V.Map F V.omega L
  measurable : ∀ n, V.mem n V.omega → Meas V.toSets X b S β (V.app F n)
  projections : ∃ dflt T P, V.mem dflt S ∧ ZeroCut V dflt ∧
    (∀ f, V.mem f T ↔ V.Map f S S) ∧ V.Map P V.omega T ∧
    ∀ n, V.mem n V.omega → Meas V.toSets S β S β (V.app P n) ∧
      SymbolValues V S β Q π ρ R Y M dflt n (V.app P n) ∧
      ∀ x, V.mem x X → V.app (V.app P n) (V.app K x) = V.app (V.app N x) n ∧
        V.app (V.app F n) x = V.app (V.app P n) (V.app g x)
  agrees : ∀ x, V.mem x E → ∀ n, V.mem n V.omega →
    V.app (V.app F n) x = V.app (V.app N x) n

/-- The input g is measurable. Only pointwise equality with K on the
given internal subset E is needed. No measurability of E or K is used. -/
theorem agreed_symbol_roster
    (sc : SymbolChart V k S z X J W A π Q B ρ N O K d α β I R)
    (rd : PairReader V S π ρ Y G M) (mg : Meas V.toSets X b S β g)
    (sub : V.sub E X) (eq : ∀ x, V.mem x E → V.app g x = V.app K x) :
    ∃ L F, AgreedSymbols V X b S β Q π ρ R Y M N K g E L F := by
  obtain ⟨dflt,T,P,md,zd,space,mP,proj⟩ := symbol_chart_projections sc rd
  obtain ⟨L,F,ml,mF,rows⟩ := compose_symbol_roster mg mP (fun n mn => (proj n mn).1)
  refine ⟨L,F,ml,mF,fun n mn => (rows n mn).1,⟨dflt,T,P,md,zd,space,mP,?_⟩,?_⟩
  · intro n mn
    obtain ⟨meas,vals,read⟩ := proj n mn
    exact ⟨meas,vals,fun x mx => ⟨read x mx,(rows n mn).2 x mx⟩⟩
  intro x ex n mn
  have mx := sub _ ex
  rw [(rows n mn).2 x mx,eq x ex]
  exact (proj n mn).2.2 x mx

end
end IU11122
