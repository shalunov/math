import PlayAt824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

variable (j : Inner N M) {E p r S : N.obj}

/-- The outside quantifier over counterplays is unrestricted. In particular
an old strategy wins against every new play if it wins inside. -/
theorem fixed_strategy (cp : code N p) (rr : real N r) (m : strategy N S)
    (E : N.obj) (side : Bool) :
    strategy M (j.i S) ∧
    (wins M (j.i E) (j.i p) (j.i r) (j.i S) side ↔ wins N E p r S side) ∧
    ∃ g, real N g ∧
      ((∃ x, Tree.projection N g x) ↔ loss N E p r S side) ∧
      ((∃ x, Tree.projection M (j.i g) x) ↔ loss M (j.i E) (j.i p) (j.i r) (j.i S) side) ∧
      certificate j (wins N E p r S side) g := by
  obtain ⟨W,w⟩ := Approx.dictionary j.inside
  obtain ⟨s,rs,_,b⟩ := as_real j.inside W side m
  obtain ⟨D,u⟩ := Bad.system j.inside cp.1 rr false (!side)
  obtain ⟨g,rg,l,t,z⟩ := Layer.projection j D (legal_in j.inside W E side rs)
    (fix_in j.inside W true) (fix_in j.inside W false)
    (legal_up j W E side rs) (fix_up j W true) (fix_up j W false)
  have a := fixed_search (E := E) j.inside cp rr u w m b
  have c := fixed_search (E := j.i E) j.outside ((j.code_iff p).mpr cp) ((j.real_iff r).mpr rr)
    (Bad.raised j cp.1 rr u) (upward j w) (strategy_up j m) (describes_up j w rs m b)
  refine ⟨strategy_up j m,?_,g,rg,l.trans a,t.trans c,
    fun win => z fun e => win_iff.mp win (a.mp e)⟩
  rw [win_iff,win_iff,← l.trans a,← t.trans c]
  exact ((internal_transfer j).2.2.1 g rg).1

def determined (M : Sets.{u}) (E p r : M.obj) :=
  ∃ (side : Bool) (S : M.obj), strategy M S ∧ wins M E p r S side

theorem determined_up (cp : code N p) (rr : real N r) (a : determined N E p r) :
    determined M (j.i E) (j.i p) (j.i r) := by
  obtain ⟨side,S,m,w⟩ := a
  obtain ⟨u,v,_⟩ := fixed_strategy j cp rr m E side
  exact ⟨side,_,u,v.mpr w⟩
end Brief824.Game
