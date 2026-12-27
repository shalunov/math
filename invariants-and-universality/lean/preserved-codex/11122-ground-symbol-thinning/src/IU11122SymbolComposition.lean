import IU11122SymbolProjections
import IU11122CoordinateThinning

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b μ S β g f p P T L F n E H K Z : V.obj}
variable {k z J W A π Q B ρ N O d α I R Y G M : V.obj}

/-- Pull back first through the symbol projection, then through g.
The intermediate domain condition follows from the actual graph of g. -/
theorem symbol_composition_meas (mg : Meas V.toSets X b S β g)
    (mp : Meas V.toSets S β S β p) (mf : V.Map f X S)
    (read : ∀ x, V.mem x X → V.app f x = V.app p (V.app g x)) :
    Meas V.toSets X b S β f := by
  refine ⟨mf,?_⟩
  intro a ma
  obtain ⟨u,mu,pu⟩ := mp.2 _ ma
  obtain ⟨v,mv,pv⟩ := mg.2 _ mu
  refine ⟨v,mv,fun x => (pv x).trans (and_congr_right fun mx => ?_)⟩
  rw [read x mx]
  exact (pu _).trans (and_iff_right (mg.1.2 _ mx).1)

/-- Membership-language formula connecting the nth projection with
a candidate composite graph. All three applications have graph witnesses. -/
def ComposedSymbol (V : ZFCModel.{0}) (X g P n f : V.obj) :=
  ∃ p, V.atPair P n p ∧ ∀ x, V.mem x X →
    ∃ y z, V.atPair g x y ∧ V.atPair p y z ∧ V.atPair f x z

theorem dComposedSymbol (V : ZFCModel.{0}) (X g P n f : Nat) :
    V.D (fun s => ComposedSymbol V (s X) (s g) (s P) (s n) (s f)) := by
  unfold ComposedSymbol
  int16410

/-- Collect all compositions in the map space of functions X → S.
Bounded internal choice uses the graph formula alone. -/
theorem compose_symbol_roster (mg : Meas V.toSets X b S β g)
    (mP : V.Map P V.omega T)
    (meas : ∀ n, V.mem n V.omega → Meas V.toSets S β S β (V.app P n)) :
    ∃ L F, (∀ f, V.mem f L ↔ V.Map f X S) ∧ V.Map F V.omega L ∧
      ∀ n, V.mem n V.omega → Meas V.toSets X b S β (V.app F n) ∧
        ∀ x, V.mem x X → V.app (V.app F n) x = V.app (V.app P n) (V.app g x) := by
  obtain ⟨L,space⟩ := V.map_space X S
  obtain ⟨r,rel⟩ := V.relate V.omega L (push X (push g (V.env P)))
    (fun s => ComposedSymbol V (s 2) (s 3) (s 4) (s 0) (s 1))
    (dComposedSymbol V 5 6 7 0 1)
  change V.Rel V.omega L r (ComposedSymbol V X g P) at rel
  obtain ⟨F,mF,sel⟩ := select rel (by
    intro n mn
    have mp := (meas n mn).1
    obtain ⟨f,mf,read⟩ := compose_internal mg.1 mp
    refine ⟨f,(space f).mpr mf,_,(mP.2 _ mn).2,?_⟩
    intro x mx
    have row := mg.1.2 x mx
    have fx := (mf.2 x mx).2
    rw [read x mx] at fx
    exact ⟨_,_,row.2,(mp.2 _ row.1).2,fx⟩)
  refine ⟨L,F,space,mF,?_⟩
  intro n mn
  have mf := (space _).mp (mF.2 _ mn).1
  obtain ⟨p,np,rows⟩ := sel n mn
  obtain rfl := map_at mP np
  have eq (x) (mx : V.mem x X) :
      V.app (V.app F n) x = V.app (V.app P n) (V.app g x) := by
    obtain ⟨y,z,xy,yz,xz⟩ := rows x mx
    rw [map_at mf xz,map_at mg.1 xy,map_at (meas n mn).1 yz]
  exact ⟨symbol_composition_meas mg (meas n mn) mf eq,eq⟩

end
end IU11122
