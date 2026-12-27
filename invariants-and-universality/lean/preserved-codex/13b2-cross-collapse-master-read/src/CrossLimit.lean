import CrossCut
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

theorem at_prefix (it : Iteration M P L T D) (g : Meets M P L G)
    (ha : M.mem a M.omegaTwo) (c : Cut M P a Q) (h : p ∈ G) (u : Prefix M p a q) :
    q ∈ segment M G Q := by
  obtain ⟨b,l,_⟩ := it.projections.restrict _ ha _ _ (g.inside _ h) u
  exact ⟨g.weak _ _ h b l,(c q).mpr ⟨b,prefix_early u⟩⟩

theorem cut_inside {S : M.obj} (c : Cut M P a Q) (d : Cut M P b S) (l : M.sub a b) :
    M.sub Q S := fun _ h => (d _).mpr ⟨((c _).mp h).1,
      fun _ k => l _ (((c _).mp h).2 _ k)⟩

theorem segment_twice {S : M.obj} (c : Cut M P a Q) (d : Cut M P b S) (l : M.sub a b) :
    segment M (segment M G S) Q = segment M G Q := by
  ext x
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,cut_inside c d l _ h.2⟩,h.2⟩⟩

theorem maximal_filter (o : OrderOn M P L) {H : Set M.obj}
    (g : Meets M P L G) (h : Meets M P L H) (s : G ⊆ H) : G = H := by
  apply Set.Subset.antisymm s
  intro x hx
  obtain ⟨D,b⟩ := M.cut P (push P (push L (M.env x)))
    (fun u => M.atPair (u 2) (u 0) (u 3) ∨ ¬common M (u 1) (u 2) (u 0) (u 3))
    (by unfold common; int16410)
  change ∀ p, M.mem p D ↔ M.mem p P ∧ (M.atPair L p x ∨ ¬common M P L p x) at b
  have d : DenseOn M P L D := by
    refine ⟨fun _ k => ((b _).mp k).1,?_⟩
    intro p hp
    by_cases l : common M P L p x
    · obtain ⟨q,k,t,v⟩ := l
      exact ⟨_,(b q).mpr ⟨k,.inl v⟩,t⟩
    exact ⟨_,(b p).mpr ⟨hp,.inr l⟩,o.refl _ hp⟩
  obtain ⟨p,hp,t⟩ := g.meets D d
  obtain ⟨q,hq,u,v⟩ := h.directed _ _ (s t) hx
  exact g.weak _ _ t (h.inside _ hx) (((b _).mp hp).2.resolve_right
    (fun no => no ⟨q,h.inside _ hq,u,v⟩))

def allShorter (M : ZFCModel.{0}) (G : Set M.obj) (a Q : M.obj) : Set M.obj :=
  { p | M.mem p Q ∧ ∀ i, M.mem i a → ∀ q, Prefix M p i q → q ∈ G }

/-- The printed filter test is material at a limit. No compactness assumption
on compatible shorter restrictions is used. -/
theorem limit_test (it : Iteration M P L T D) (ha : M.mem a M.omegaTwo) (c : Cut M P a Q)
    (g : Generic (internalOrder it.orderOn) G) :
    Meets M Q L (allShorter M G a Q) ↔ segment M G Q = allShorter M G a Q := by
  have m := (meeting_iff _).mp (segment_generic it ha c g)
  constructor
  · intro l
    apply maximal_filter (cut_order it.orderOn c) m l
    intro p hp
    refine ⟨hp.2,?_⟩
    intro i hi q u
    obtain ⟨R,r⟩ := cut_exists M P i
    exact (at_prefix it ((meeting_iff _).mp g)
      (M.laws.omegaTwo_spec.1.1.1 _ ha _ hi) r hp.1 u).1
  exact fun eq => eq ▸ m

end IU13B2.Dyadic.Cross
