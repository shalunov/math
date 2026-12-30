import IU13BMountNearIndexed
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Frame.Uniform IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Pattern
set_option maxHeartbeats 37000000
set_option maxRecDepth 16000
variable {V : ZFCModel.{0}} {P Raw k X F N Var Global : V.obj}
variable {T T' : V.obj → V.obj → V.obj → Prop} {D D' : V.obj → Prop}

variable {q d e i j m a g U f x z y h r w Ω S : V.obj}
variable (s : Stock V P Raw k X F N Var Global)
variable (tr : ∀ U S, V.atPair X U S → V.isTrans U)
variable (large : ∀ U S, V.atPair X U S → V.sub V.omega U)

include s tr in
theorem set_slots (qw : V.mem q V.omega) :
    Single V Raw k X F N (fun _ _ g => ∀ i, V.mem i q →
      V.mem (V.app g (V.succ i)) (V.app g V.empty)) (fun j => V.mem j (V.succ q)) := by
  let pars := push V.omega (push V.empty (push Raw (push k (push X (push F (V.env N))))))
  have h : ∀ i, V.mem i V.omega → ∃ b, b = V.succ i ∧
      SetFrontAt V V.omega V.empty Raw k X F N i b := by
    refine V.induct pars _ setFront_spec ?_ ?_
    · refine ⟨_,rfl,?_⟩
      change Single V Raw k X F N (fun _ _ => SetFront V V.empty V.empty) (fun j => V.mem j V.one)
      exact (negate s (falsity s)).change (fun _ _ _ _ _ _ _ =>
        ⟨fun _ _ h => (V.laws.empty_spec _ h).elim,fun _ h => h⟩) (fun _ _ h => h.elim)
    intro i iw h
    obtain ⟨_,rfl,z⟩ := h
    change Single V Raw k X F N (fun _ _ => SetFront V V.empty i) (fun j => V.mem j (V.succ i)) at z
    refine ⟨_,rfl,?_⟩
    change Single V Raw k X F N (fun _ _ => SetFront V V.empty (V.succ i))
      (fun j => V.mem j (V.succ (V.succ i)))
    apply (conjoin s z (contained_slot s tr iw)).change
    · intro U S us r rn g gm
      rw [setFront_iff iw gm,setFront_iff (V.laws.infinity.1.2 _ iw) gm]
      constructor
      · intro hh j ji
        rcases (V.mem_succ _ _).mp ji with v|rfl
        · exact hh.1 _ v
        exact hh.2
      exact fun hh => ⟨fun j ji => hh _ (below_top ji),hh i (at_top _ _)⟩
    exact fun _ _ v => v.elim (fun u => below_top u) id
  obtain ⟨_,rfl,t⟩ := h _ qw
  change Single V Raw k X F N (fun _ _ => SetFront V V.empty q) (fun j => V.mem j (V.succ q)) at t
  exact t.change (fun _ _ _ _ _ _ gm => setFront_iff qw gm) (fun _ _ h => h)

end Arena.Policies.NodeCode.Pattern
end IU13B1.Neeman
