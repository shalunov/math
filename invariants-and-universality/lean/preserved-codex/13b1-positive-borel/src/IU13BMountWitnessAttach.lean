import IU13BMountWitnessRegister
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

def Supports (e : Equipped a₀ Tree Subtype High Cap) (v u : M.obj) :=
  ∃ k d τ p,
    M.mem k M.omega ∧ M.atPair e.atoms.arity u (M.succ (M.succ k)) ∧
    M.atPair e.atoms.arity v (M.succ (M.succ k)) ∧
    M.atPair e.atoms.domain u d ∧ M.atPair e.atoms.domain v τ ∧ M.mem τ d ∧
    AcrossRanks a₀ (M.succ k) p query ∧
    M.mem (fitted a₀ p (key a₀ (M.succ k)) v) (M.app e.payload u) ∧
    Rule5FreeInPrefix M a₀.free (fitted a₀ p (key a₀ (M.succ k)) v) (M.succ k)

def Attached (e : Equipped a₀ Tree Subtype High Cap) :=
  ∀ v u, M.mem v e.atoms.types → M.mem u e.atoms.types →
    (M.atPair e.atoms.subtype v u ↔ Supports e v u)

theorem attachment (e : Equipped a₀ Tree Subtype High Cap) :
    ∃ L, ∀ h c, Attached (e.bind L h c) := by
  obtain ⟨R,tbl⟩ := atlas a₀
  obtain ⟨A,get⟩ := keys_all a₀
  obtain ⟨L,reg⟩ := register e R A
  refine ⟨L,?_⟩
  intro h c v u vt ut
  apply (reg.2 _ _ vt ut).trans
  constructor
  · rintro ⟨k,q,n,τ,d,p,K,l,r,m,b,B,kw,rfl,rfl,ua,va,ud,vd,td,raw,ok,kb,fk,rfl,rfl,rfl,rfl,up,hit,free⟩
    have qw := M.laws.infinity.1.2 _ kw
    have ek := (get _ _ qw kb).mp fk
    subst K
    rw [←map_at e.pm up] at hit
    exact ⟨k,d,τ,p,kw,ua,va,ud,vd,td,(tbl _ _ qw raw).mp ok,hit,free⟩
  rintro ⟨k,d,τ,p,kw,ua,va,ud,vd,td,ac,hit,free⟩
  have qw := M.laws.infinity.1.2 _ kw
  have kd := key_small a₀ qw
  exact ⟨k,_,_,τ,d,p,_,_,_,_,_,_,kw,rfl,rfl,ua,va,ud,vd,td,ac.1.1,
    (tbl _ _ qw ac.1.1).mpr ac,kd,(get _ _ qw kd).mpr rfl,rfl,rfl,rfl,rfl,(e.pm.2 _ ut).2,hit,free⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
