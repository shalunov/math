import IU885Path

/-! The piece number can be a nonstandard natural. The program prepends
that many zero bits by an internal induction on the piece index. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF Column Machine
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {i k w p a b : M}
noncomputable section

theorem pair01 : PairOK (∅ₘ : M) (num 1) :=
  ⟨zero_nat,num_nat 1,num_ne (by decide : 0 < 1)⟩

def StartOp (d k p a b : M) :=
  ∀ i w, i ∈ₘ ωₘ → Address d k i w → Do p a b ∅ₘ (num 1) i w

def CanStart (d k : M) :=
  ∀ a b, a ∈ₘ ωₘ → b ∈ₘ ωₘ → Build a (fun p => StartOp d k p a b)

set_option maxHeartbeats 11000000 in
set_option maxRecDepth 8000 in
theorem can_start : ∀ k : M, k ∈ₘ ωₘ → CanStart (dbl M) k := by
  refine omega_induction (CanStart (dbl M)) (by iu884_formula) ?_ ?_
  · intro a b ha hb
    refine (push_emit pair01 ha hb true).map ?_
    intro P t i w hi u
    obtain ⟨_,h,rfl⟩ := address_zero u
    let x : Index M := ⟨i,hi⟩
    rw [twice_graph.1.2.2 _ _ _ h (low_edge x)]
    exact t x
  intro k _ ih a b ha hb
  refine link (L:=fun m P => StartOp (dbl M) k P a m)
    (R:=fun m P => DoubleIt P m b ∅ₘ (num 1))
    (fun m hm => ih a m ha hm) (fun m hm => double_emit pair01 hm hb) ?_
  intro m _ P t u i w hi h
  obtain ⟨_,v,d⟩ := address_back twice_graph h
  exact (t _ _ hi v).thenDo (u _ _ d) pair01.2.2

end
end InvariantsUniversality.Internal884.Q885
