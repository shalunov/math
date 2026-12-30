import IU13BNativeGStarSameBankNode
import IU13BNativeGStarGroundOfferCut
import IU13BNativeGStarSelectedRegisters

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
open IU13B2.Dyadic.InternalTree.Loom

namespace IU13B1.NativeGstar
variable {M : ZFCModel.{0}}

/-- Literal local read law for the existing original legal move
table, tied to the actual complete historical rows and the nominal
three-field move. No legality for a particular candidate is assumed. -/
def OriginalIIRowRead (M : ZFCModel.{0})
    (Atoms : GStarAtoms M) (h Moves Legal Ranked HistoryLength rankX prevU lens words subtypes xs : M.obj) :
    Prop :=
  ∀ y, M.mem y Moves →
    (M.atPair Legal h y ↔ ∃ r : GStarRound M,
      M.atPair Ranked h (packet r) ∧ r.n = M.app HistoryLength h ∧
      y = IITriple M r.l r.t r.u ∧ GStarII Atoms r rankX prevU lens words subtypes xs)

/-- An authentic lowered type for the selected historical row produces
an actual edge in the original game. Node truth is checked in that
token's same payload; the move submitted to A is the original triple. -/
theorem actual_original_same_history_lower_edge
    {Atoms : GStarAtoms M} (r : GStarRound M)
    {h Moves Legal Ranked HistoryLength rankX prevU lens words subtypes xs Words Types
      oldD newD fullWord Requests Codes Payload Marks Lang I S g Bank j q k Tree : M.obj}
    (rowLaw : OriginalIIRowRead M Atoms h Moves Legal Ranked HistoryLength rankX prevU lens words subtypes xs)
    (rowRead : M.atPair Ranked h (packet r)) (nRead : r.n = M.app HistoryLength h)
    (stock : M.mem (IITriple M r.l r.t r.u) Moves)
    (nw : M.mem r.n M.omega) (nonzero : r.n ≠ M.empty)
    (kw : M.mem r.k M.omega) (lw : M.mem r.l r.n)
    (tm : M.Map r.t r.k M.omega)
    (xsMap : M.Map xs r.n Atoms.X) (sm : M.Map r.s r.k Atoms.X)
    (sRead : ∀ i, M.mem i r.k → M.mem i r.n ∧ M.app r.s i = M.app xs i)
    (lm : M.Map lens r.n M.omega) (wm : M.Map words r.n Words) (sw : M.Map subtypes r.n Types)
    (kPrev : r.k = M.succ (M.app lens r.l))
    (oldWord : M.Map (M.app words r.l) (M.app lens r.l) M.omega)
    (fullMap : M.Map fullWord M.omega M.omega)
    (oldRead : M.sub (M.app words r.l) fullWord) (newRead : M.sub r.t fullWord)
    (type : M.mem r.u Atoms.types) (arity : M.atPair Atoms.arity r.u (M.succ (M.succ r.k)))
    (elastic : M.mem r.u Atoms.elastic)
    (registry : ∀ token σ τ, Atoms.node token σ τ ↔ ActualPayloadNode M Payload Marks token σ τ)
    (markMap : M.Map Marks Requests Codes) (request : M.mem (M.ordered r.s r.t) Requests)
    (jI : M.mem j I) (chosen : M.app Payload r.u = M.app Bank j)
    (registered : M.mem (M.app Marks (M.ordered r.s r.t)) (M.app Lang j))
    (truth : ∀ k', M.mem k' I → typeTruth M (M.app Lang k') S g (M.app Bank k'))
    (codeRead : M.mem (M.ordered (M.app Marks (M.ordered r.s r.t)) g) S ↔
      M.mem (M.ordered q (M.ordered k r.t)) Tree)
    (actualNode : M.mem (M.ordered q (M.ordered k r.t)) Tree)
    (prevDomain : M.atPair Atoms.domain prevU oldD)
    (newDomain : M.atPair Atoms.domain r.u newD) (domainStrict : M.mem oldD newD)
    (exceeds : M.atPair Atoms.exceeds r.u (M.app subtypes r.l)) :
    M.atPair Legal h (IITriple M r.l r.t r.u) := by
  have node := actual_same_bank_node_from_scoped_truth registry markMap request
    ⟨j,jI,chosen,registered⟩ truth codeRead actualNode
  have legal := actual_original_nonroot_II_from_local_fields (b := Atoms) (rankX := rankX)
    r nw nonzero kw lw tm xsMap sm sRead lm wm sw kPrev oldWord fullMap oldRead newRead
    type arity elastic node prevDomain newDomain domainStrict exceeds
  exact (rowLaw _ stock).mpr ⟨r,rowRead,nRead,rfl,legal⟩

end IU13B1.NativeGstar
