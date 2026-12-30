import InternalMaps16410

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock
variable {V : ZFCModel.{0}}

/-- The free slots of a code, read from the supplied free-variable relation,
are all in the internally finite initial segment q. -/
def Rule5FreeInPrefix (V : ZFCModel.{0}) (Free p q : V.obj) : Prop :=
  ∀ i, V.mem (V.ordered p i) Free → V.mem i q

/-- Keep exactly the internally finite prefix of the actual argument
tuple, and fill all remaining slots with the original empty value.
Unlike the root-only dcp this includes every actual node parameter. -/
def NativePaddedDcpPrefix (V : ZFCModel.{0}) (Low Ω Zero q g a : V.obj) : Prop :=
  V.Map a Ω Low ∧
    (∀ i, V.mem i q → ∃ x, V.atPair g i x ∧ V.atPair a i x) ∧
    ∀ i, V.mem i Ω → ¬ V.mem i q → V.atPair a i Zero

theorem native_actual_padded_dcp_prefix
    {Low q g : V.obj}
    (incl : V.sub q V.omega) (gm : V.Map g V.omega Low)
    (zero : V.mem V.empty Low) :
    ∃ a, NativePaddedDcpPrefix V Low V.omega V.empty q g a ∧
      (∀ i, V.mem i q → V.app a i = V.app g i) := by
  classical
  obtain ⟨a,r⟩ := V.relate V.omega Low (push q (push g (V.env V.empty)))
    (fun s => (V.mem (s 0) (s 2) ∧ V.atPair (s 3) (s 0) (s 1)) ∨
      (¬ V.mem (s 0) (s 2) ∧ s 1 = s 4)) (by sets16410)
  change V.Rel V.omega Low a (fun i x =>
    (V.mem i q ∧ V.atPair g i x) ∨ (¬ V.mem i q ∧ x = V.empty)) at r
  obtain ⟨am,read⟩ := r.map (by
    intro i iw
    by_cases iq : V.mem i q
    · exact ⟨_,(gm.2 _ iw).1,.inl ⟨iq,(gm.2 _ iw).2⟩,
        fun _ _ h => h.elim (fun h => (map_at gm h.2).symm) (fun h => (h.1 iq).elim)⟩
    · exact ⟨V.empty,zero,.inr ⟨iq,rfl⟩,
        fun _ _ h => h.elim (fun h => (iq h.1).elim) And.right⟩)
  have prior (i) (ii : V.mem i q) : V.app a i = V.app g i :=
    (read _ (incl _ ii)).elim (fun h => (map_at gm h.2).symm) (fun h => (h.1 ii).elim)
  refine ⟨a,⟨am,?_,?_⟩,prior⟩
  · intro i ii
    exact ⟨_,(gm.2 _ (incl _ ii)).2,prior _ ii ▸ (am.2 _ (incl _ ii)).2⟩
  · intro i iw out
    have eq : V.app a i = V.empty :=
      (read _ iw).elim (fun h => (out h.1).elim) And.right
    exact eq ▸ (am.2 _ iw).2

end IU13B1.RankClock
