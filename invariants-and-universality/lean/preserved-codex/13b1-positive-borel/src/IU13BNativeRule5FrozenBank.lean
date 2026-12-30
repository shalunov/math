import IU13BNativeRule5FrozenRelation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

/-- Every valuation is a subset of the product of Codes with the
entire function space into the union of all rank targets. This single
bound permits internal selection across nonstandard index sets. -/
theorem FrozenGlobal.bound
    {H Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S Top E D : V.obj}
    (ev : FrozenGlobal V H Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S)
    (sub : V.sub H Top) (env : ∀ g, V.mem g E ↔ V.Map g V.omega Top)
    (prod : V.Product Codes E D) : V.mem S (V.power D) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,e,nodes,_,_,_,_,_,_,truth⟩ := ev
  apply (V.laws.power_spec _ _).mpr
  intro p ps
  obtain ⟨c,g,cc,ge,rfl⟩ := (nodes _).mp ((truth _).mp ps).1
  have m := (e _).mp ge
  exact (prod _).mpr ⟨_,_,cc,(env g).mpr
      ⟨m.1,fun i iw => ⟨sub _ (m.2 _ iw).1,(m.2 _ iw).2⟩⟩,rfl⟩

/-- Select all the genuine evaluation tables in a single internal map
on the original tower, using the same names and parser at every rank. -/
theorem frozen_global_bank
    {P Raw Names Codes EL ER ML MR Mk Fl Fr Bdy θ Tower : V.obj}
    (sy : Frame.Syntax V P Raw) (prod : V.Product Raw Names Codes)
    (rd : RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy) (tower : levels V θ Tower)
    (Par Var Global : V.obj) :
    ∃ Sats Bound, V.Map Sats (V.succ θ) Bound ∧
      ∀ ν S, V.mem ν (V.succ θ) → V.atPair Sats ν S →
        FrozenGlobal V (V.app Tower ν) Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S := by
  obtain ⟨Targets,m⟩ := tower.1
  obtain ⟨E,env⟩ := V.map_space V.omega (V.sUnion Targets)
  obtain ⟨D,nodes⟩ := V.cartesian Codes E
  obtain ⟨R,rel⟩ := frozen_global_relation V (V.succ θ) Tower (V.power D) Codes
    EL ER ML MR Mk Par Var Global Fl Fr Bdy
  obtain ⟨Sats,sm,read⟩ := select rel (by
    intro ν nv
    have sub : V.sub (V.app Tower ν) (V.sUnion Targets) :=
      fun _ x => (V.laws.union_spec _ _).mpr ⟨_,(m.2 _ nv).1,x⟩
    obtain ⟨S,ev⟩ := frozen_global_exists sy prod rd (V.app Tower ν) Par Var Global
    exact ⟨S,ev.bound sub env nodes,_,(m.2 _ nv).2,ev⟩)
  refine ⟨Sats,_,sm,?_⟩
  intro ν S nv νS
  obtain ⟨H,νH,ev⟩ := read _ nv
  rw [← map_at sm νS,map_at m νH]
  exact ev

end IU13B1.RankClock.Rule5.Scope
