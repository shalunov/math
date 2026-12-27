import RealCompleteness1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {S z t v r f m L σ τ d x y : M.obj} (G : GroupCode M)

theorem group_cancel {a b c : M.obj} (ha : M.mem a G.carrier) (hb : M.mem b G.carrier)
    (hc : M.mem c G.carrier) (e : G.prod a c = G.prod b c) : a = b := by
  have k := congrArg (fun u => G.prod u (G.inverse c)) e
  have inv : G.prod c (G.inverse c) = G.id := (G.inv_law _ hc).2
  have un {u} (hu : M.mem u G.carrier) : G.prod u G.id = u := (G.unit_law _ hu).2
  rw [assoc G ha hc (inverse_mem G hc),assoc G hb hc (inverse_mem G hc),inv,un ha,un hb] at k
  exact k

theorem group_switch {a b c : M.obj} (h : Abelian G) (ha : M.mem a G.carrier)
    (hb : M.mem b G.carrier) (hc : M.mem c G.carrier) :
    G.prod (G.prod a b) c = G.prod (G.prod a c) b := by
  rw [assoc G ha hb hc,h _ _ hb hc,assoc G ha hc hb]

theorem group_exchange {a b c u : M.obj} (h : Abelian G) (ha : M.mem a G.carrier)
    (hb : M.mem b G.carrier) (hc : M.mem c G.carrier) (hu : M.mem u G.carrier) :
    G.prod (G.prod a b) (G.prod c u) = G.prod (G.prod a c) (G.prod b u) := by
  rw [← assoc G (product_mem G ha hb) hc hu,group_switch G h ha hb hc,
      assoc G (product_mem G ha hc) hb hu]

theorem action_sum (n : NormSpace G s.Q s.R s.f s.g s.w σ d)
    (a b : MagnitudeCut s) (hx : M.mem x G.carrier) :
    joinVal M σ (a+b).obj x = G.prod (joinVal M σ a.obj x) (joinVal M σ b.obj x) :=
  n.laws.add _ _ _ a.valid b.valid hx

theorem action_mul (n : NormSpace G s.Q s.R s.f s.g s.w σ d)
    (a b : MagnitudeCut s) (hx : M.mem x G.carrier) :
    joinVal M σ (a*b).obj x = joinVal M σ a.obj (joinVal M σ b.obj x) :=
  n.laws.mul _ _ _ a.valid b.valid hx

theorem action_balance {a b : MagnitudeCut s} (l : SignedLine M s.Q s.R S)
    (n : NormSpace G s.Q s.R s.f s.g s.w σ d) (u : SignedAction G s.Q s.R S σ τ)
    (h : Represents z a b) (hx : M.mem x G.carrier) :
    G.prod (joinVal M τ z x) (joinVal M σ b.obj x) = joinVal M σ a.obj x := by
  have mem (i : MagnitudeCut s) := n.action.mem G i.valid hx
  have hz := u.action.mem G (h.mem l) hx
  obtain ⟨i,j,k,e⟩ := h
  have r : G.prod (joinVal M τ z x) (joinVal M σ j.obj x) = joinVal M σ i.obj x := by
    rcases k with ⟨p,rfl⟩|⟨p,rfl,g⟩
    · rw [p,u.pos _ _ i.valid hx,show (0 : MagnitudeCut s).obj = s.Q from rfl,n.laws.zero _ hx]
      exact (G.unit_law _ (mem i)).2
    have v : j.obj ≠ s.Q := fun eq => g (MagnitudeCut.unique eq)
    rw [p,u.neg _ _ j.valid v hx,show (0 : MagnitudeCut s).obj = s.Q from rfl,n.laws.zero _ hx]
    exact (G.inv_law _ (mem j)).1
  apply group_cancel G (product_mem G hz (mem b)) (mem a) (mem j)
  rw [group_switch G n.abelian hz (mem b) (mem j),r,← action_sum G n i b hx,
    ← action_sum G n a j hx,e,Lean.Grind.Semiring.add_comm i]

end IU1796.History
