import CrossReceiver
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

namespace Stage

theorem from_slice (it : Iteration M P L T D) (ha : M.mem a M.omegaTwo)
    (hs : M.mem (M.succ a) M.omegaTwo) (left : Cut M P a Q) (right : Cut M P (M.succ a) R)
    {N E T₀ D₀ : M.obj} (l : LocalTables (graph (cut_order it.orderOn left)) a N E T₀ D₀)
    (cut : Slice M Q a T D T₀ D₀) : Stage M P L T D Q R a := by
  refine ⟨it,ha,hs,left,right,?_⟩
  intro v u x y hx hy r k
  exact (cut.2 _ _ _ hy).mpr
    (persistent_local _ l v u _ _ hx hy r ((cut.2 _ _ _ hx).mp k))

/-- Here names and the two local tables precede all choices of generic.
The missing global construction must put these slices in T and D and
supply literal names of the refreshed carrier and order graph. -/
theorem uniform_receiver (it : Iteration M P L T D) (ha : M.mem a M.omegaTwo)
    (hs : M.mem (M.succ a) M.omegaTwo) (left : Cut M P a Q) (right : Cut M P (M.succ a) R)
    (N E : M.obj) :
    ∃ T₀ D₀, LocalTables (graph (cut_order it.orderOn left)) a N E T₀ D₀ ∧
      (Slice M Q a T D T₀ D₀ →
        ∃ s : Stage M P L T D Q R a, ∀ {G : Set M.obj} (g : Generic (internalOrder it.orderOn) G)
          (A : Stock (s.world g)) (W : Presentation (tripleOrder A)),
          (s.before g).name N = W.carrier → (s.before g).name E = W.edges →
          (∀ p x, M.mem p R → Prefix M p a x →
            (p ∈ segment M G R ↔ x ∈ segment M G Q ∧
              ∀ v, M.atPair p a v → (s.before g).name v ∈ s.active g A)) ∧
          ∃ z : Generic (tripleOrder A) (s.active g A),
            Generic (successor A (factor_first z)) (secondFilter z) ∧
            joint A (factor_first z) (secondFilter z) = s.active g A) := by
  obtain ⟨T₀,D₀,l⟩ := localized (graph (cut_order it.orderOn left)) a N E
  refine ⟨T₀,D₀,l,?_⟩
  intro cut
  have s := from_slice it ha hs left right l cut
  refine ⟨s,?_⟩
  intro G g A W cn ed
  have h := s.realize_slice g A cut (local_realized s.site l (s.before g) A W cn ed)
  have z := s.active_generic g A h
  exact ⟨fun _ _ hp pr => s.successor_test g A h hp pr,z,factor_second z,factor_eq z⟩
end Stage

end IU13B2.Dyadic.Cross
