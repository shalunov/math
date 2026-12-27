import IU891HistoryRows
import IU884Histories

/-! Pull the internal payoff back along the native deal of two graph codes. -/

open IU823FO IU823FO.Address Classical
open InvariantsUniversality
open InvariantsUniversality.Internal884
  (MapOn History Strategy edge edge_iff op_spec nat_sub Sub ZF Follows)
noncomputable section

namespace IU891.ReverseAD

universe u
attribute [local instance] IU891.ReverseZF.structureOf IU891.ReverseZF.zf
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {M : Model.{u}} {r h a b : M.obj} {f p q : Fn M} {n i : N M}

open InvariantsUniversality.Internal884.Bind (deal deals first second moment divD)

/-- Splitting an internal play and then dealing it again gives that exact play. -/
theorem reinterleave (r : M.obj) : deal (left r) (right r) = val M r := by
  funext j
  rcases parity j with ⟨k,rfl|rfl⟩
  · exact first _ _ k
  · exact second _ _ k

theorem split_play (g : MapOn r M.omega M.omega) :
    Inside (left (M:=M) r) ∧ Inside (right (M:=M) r) ∧
      Graph (deal (left r) (right r)) r := by
  refine ⟨inside_left r,inside_right r,?_⟩
  rw [reinterleave]
  exact graph_of_play g

def wins_pair (A z : M.obj) :=
  ∃ f g r, z = M.ordered f g ∧ Graph (val M f) f ∧ Graph (val M g) g ∧
    M.mem r A ∧ Graph (deal (val M f) (val M g)) r

theorem pair_event (A : M.obj) :
    ∃ W, ∀ z, M.mem z W ↔ wins_pair (M:=M) A z := by
  obtain ⟨W,e⟩ := IU823FO.sep (M:=M) (Internal884.prod (boards M) (boards M))
    (p := wins_pair (M:=M) A) (by
      unfold wins_pair Graph deal
      repeat' first | with_reducible apply divD | fo7)
  refine ⟨W,fun z => (e z).trans ⟨And.right,fun k => ⟨?_,k⟩⟩⟩
  obtain ⟨f,g,_,rfl,hf,hg,_⟩ := k
  exact pair_mem.mpr ⟨board_of_graph hf,board_of_graph hg⟩

variable {A W z : M.obj}

theorem pair_typed (e : ∀ z, M.mem z W ↔ wins_pair (M:=M) A z)
    (z : M.obj) (hz : M.mem z W) : ∃ p q, pairPlay (M:=M) p q z := by
  obtain ⟨f,g,_,hz',hf,hg,_⟩ := (e z).mp hz
  exact ⟨_,_,f,g,hf,hg,hz'⟩

/-- Every representation of the same pair has the same payoff. -/
theorem pair_mem_iff (e : ∀ z, M.mem z W ↔ wins_pair (M:=M) A z)
    (k : Graph (deal p q) r) (w : pairPlay p q z) : M.mem z W ↔ M.mem r A := by
  obtain ⟨f,g,hf,hg,rfl⟩ := w
  rw [e]
  constructor
  · rintro ⟨x,y,b,d,_,_,hb,h⟩
    obtain ⟨rfl,rfl⟩ := IU823FO.op_inj (M:=M) d
    rw [hf.fun_eq,hg.fun_eq] at h
    exact h.eq k ▸ hb
  · intro hr
    exact ⟨f,g,r,rfl,by rwa [hf.fun_eq],by rwa [hg.fun_eq],hr,
      by rwa [hf.fun_eq,hg.fun_eq]⟩

theorem payoff_iff (e : ∀ z, M.mem z W ↔ wins_pair (M:=M) A z)
    (hp : Inside p) (hq : Inside q) (k : Graph (deal p q) r) :
    (∃ z, pairPlay p q z ∧ M.mem z W) ↔ M.mem r A := by
  constructor
  · rintro ⟨z,w,hz⟩
    exact (pair_mem_iff e k w).mp hz
  · intro hr
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    have w : pairPlay p q (M.ordered f g) := ⟨f,g,hf,hg,rfl⟩
    exact ⟨_,w,(pair_mem_iff e k w).mpr hr⟩

/-- The paired event represents exactly the requested class of internal
    paired plays, including pairs whose play graph is supplied by deals. -/
theorem paired_play_iff (e : ∀ z, M.mem z W ↔ wins_pair (M:=M) A z)
    (hp : Inside p) (hq : Inside q) :
    (∃ z, pairPlay p q z ∧ M.mem z W) ↔ ∃ r, Graph (deal p q) r ∧ M.mem r A := by
  obtain ⟨r,k⟩ := deals hp hq
  rw [payoff_iff e hp hq k]
  exact ⟨fun ha => ⟨_,k,ha⟩,fun ⟨_,l,ha⟩ => l.eq k ▸ ha⟩

end IU891.ReverseAD
