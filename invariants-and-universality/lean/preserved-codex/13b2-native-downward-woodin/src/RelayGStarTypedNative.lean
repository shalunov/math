import RelayGStarRulesNative
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel

namespace IU13B2.Dyadic.InternalTree.Loom

/-- Atomic type tables only. No global legality or winning-strategy
parameter. The realization, elasticity and syntax entries must still be
tied to their corresponding ranked model predicates. -/
structure GStarAtoms (V : ZFCModel.{0}) where
  X : V.obj
  types : V.obj
  arity : V.obj
  domain : V.obj
  elastic : V.obj
  root : V.obj
  exceeds : V.obj
  subtype : V.obj
  high : V.obj
  cap : V.obj
  node : V.obj → V.obj → V.obj → Prop

variable {V : ZFCModel.{0}}

/-- An actual each-round internal snapshot, populated by word append
during the chosen phase. The value x has not been recoded as a type move. -/
structure GStarRound (V : ZFCModel.{0}) where
  n : V.obj
  l : V.obj
  k : V.obj
  t : V.obj
  u : V.obj
  w : V.obj
  x : V.obj
  s : V.obj

def GStarII {V : ZFCModel.{0}} (b : GStarAtoms V) (r : GStarRound V)
    (rankX prevU lens words subtypes xs : V.obj) : Prop :=
  V.mem r.n V.omega ∧ V.mem r.k V.omega ∧ V.Map r.t r.k V.omega ∧
  V.mem r.u b.types ∧ V.atPair b.arity r.u (V.succ (V.succ r.k)) ∧
  V.mem r.u b.elastic ∧
  V.Map xs r.n b.X ∧ V.Map r.s r.k b.X ∧
  (∀ i, V.mem i r.k → V.mem i r.n ∧ V.app r.s i = V.app xs i) ∧
  b.node r.u r.s r.t ∧
  (∃ d, V.atPair b.domain r.u d ∧
    ((r.n = V.empty ∧ V.mem rankX d) ∨
     (r.n ≠ V.empty ∧ ∃ d', V.atPair b.domain prevU d' ∧ V.mem d' d))) ∧
  ((r.k = V.empty ∧ V.mem r.u b.root) ∨
   (r.k ≠ V.empty ∧ GStarNonroot V r.n r.l r.k r.t r.u lens words subtypes b.exceeds))

def GStarI {V : ZFCModel.{0}} (b : GStarAtoms V) (r : GStarRound V) : Prop :=
  V.mem r.w b.types ∧ V.atPair b.arity r.w (V.succ (V.succ r.k)) ∧
  V.atPair b.subtype r.w r.u ∧ V.atPair b.high r.w (V.succ r.k) ∧
  V.atPair b.cap r.w (V.succ r.k)

/-- The ordinary move is checked as itself, without being recoded as a
type move. The node from rule 3 was already checked at the II phase. -/
def GStarRaw {V : ZFCModel.{0}} (b : GStarAtoms V) (r : GStarRound V)
    (xs : V.obj) : Prop :=
  V.mem r.x b.X ∧ V.Map xs (V.succ r.n) b.X ∧ V.app xs r.n = r.x

theorem gstar_node_prefix_unique {b : GStarAtoms V} {r r' : GStarRound V}
    {rankX prevU lens words subtypes xs : V.obj}
    (h : GStarII b r rankX prevU lens words subtypes xs)
    (h' : GStarII b r' rankX prevU lens words subtypes xs) (e : r.k = r'.k) :
    r.s = r'.s := by
  have m := h.2.2.2.2.2.2.2.1
  have m' := h'.2.2.2.2.2.2.2.1
  apply model_word_eq_of_eval m (e.symm ▸ m')
  intro i hi
  exact (h.2.2.2.2.2.2.2.2.1 _ hi).2.trans
    (h'.2.2.2.2.2.2.2.2.1 _ (e ▸ hi)).2.symm

end IU13B2.Dyadic.InternalTree.Loom
