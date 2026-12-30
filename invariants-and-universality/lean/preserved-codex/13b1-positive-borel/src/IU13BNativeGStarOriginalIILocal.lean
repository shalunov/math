import IU13BNativeGStarSameBranchRuleSix

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
open IU13B2.Dyadic.InternalTree.Loom

namespace IU13B1.NativeGstar
variable {M : ZFCModel.{0}}

/-- Assemble original nonroot II legality from the authentic lowered
type's fields and exact prior history. The domain of the immediately
preceding II move is distinct from the earlier subtype referenced at l. -/
theorem actual_original_nonroot_II_from_local_fields
    {b : GStarAtoms M} (r : GStarRound M)
    {rankX prevU lens words subtypes xs Words Types oldD newD fullWord : M.obj}
    (nw : M.mem r.n M.omega) (nonzero : r.n ≠ M.empty)
    (kw : M.mem r.k M.omega) (lw : M.mem r.l r.n)
    (tm : M.Map r.t r.k M.omega)
    (xsMap : M.Map xs r.n b.X) (sm : M.Map r.s r.k b.X)
    (sRead : ∀ i, M.mem i r.k → M.mem i r.n ∧ M.app r.s i = M.app xs i)
    (lm : M.Map lens r.n M.omega) (wm : M.Map words r.n Words) (sw : M.Map subtypes r.n Types)
    (kPrev : r.k = M.succ (M.app lens r.l))
    (oldWord : M.Map (M.app words r.l) (M.app lens r.l) M.omega)
    (fullMap : M.Map fullWord M.omega M.omega)
    (oldRead : M.sub (M.app words r.l) fullWord) (newRead : M.sub r.t fullWord)
    (type : M.mem r.u b.types)
    (arity : M.atPair b.arity r.u (M.succ (M.succ r.k)))
    (elastic : M.mem r.u b.elastic) (node : b.node r.u r.s r.t)
    (prevDomain : M.atPair b.domain prevU oldD)
    (newDomain : M.atPair b.domain r.u newD) (domainStrict : M.mem oldD newD)
    (exceeds : M.atPair b.exceeds r.u (M.app subtypes r.l)) :
    GStarII b r rankX prevU lens words subtypes xs := by
  have lower := actual_rule_six_from_selected_row lw lm wm sw kPrev oldWord tm fullMap oldRead newRead exceeds
  have nk : r.k ≠ M.empty := by
    intro h
    have mem : M.mem (M.app lens r.l) r.k := by
      rw [kPrev]
      exact (M.mem_succ _ _).mpr (.inr rfl)
    exact M.laws.empty_spec _ (h ▸ mem)
  exact ⟨nw,kw,tm,type,arity,elastic,xsMap,sm,sRead,node,
    ⟨newD,newDomain,.inr ⟨nonzero,oldD,prevDomain,domainStrict⟩⟩,.inr ⟨nk,lower⟩⟩

end IU13B1.NativeGstar
