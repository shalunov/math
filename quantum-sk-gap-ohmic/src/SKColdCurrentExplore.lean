module
public import SKColdCurrentGeometry

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SKCold.Current

variable {E V : Type}

/-- State of the deterministic labeled exploration. No quotient edge is tested
twice. All edges between already reached vertices may be skipped. -/
structure ExploreState (E V : Type) where
  reached : Finset V
  untouched : Finset E

def pending (src dst : E → V) (s : ExploreState E V) : Finset E :=
  s.untouched.filter (fun e => crosses s.reached (src e) (dst e))

theorem pending_untouched {src dst : E → V} {s : ExploreState E V} {e : E}
    (he : e ∈ pending src dst s) : e ∈ s.untouched :=
  (Finset.mem_filter.mp he).1

/-- The tested combined count can depend on the entire already explored state
and the lift chosen there. Positive counts reach the other endpoint. -/
def test (src dst : E → V) (score : ExploreState E V → E → ℕ)
    (s : ExploreState E V) (e : E) : ExploreState E V :=
  ⟨if score s e=0 then s.reached else insert (src e) (insert (dst e) s.reached),
    s.untouched.erase e⟩

theorem test_reached_mono (src dst : E → V) (score : ExploreState E V → E → ℕ)
    (s : ExploreState E V) (e : E) : s.reached ⊆ (test src dst score s e).reached := by
  unfold test
  split
  · exact Finset.Subset.refl _
  · intro v hv
    exact mem_insert_of_mem (mem_insert_of_mem hv)

def scannedSafe (src dst : E → V) (n : E → ℕ) (L : Finset E) (s : ExploreState E V) : Prop :=
  s.untouched ⊆ L ∧ ∀ e ∈ L, e ∉ s.untouched →
    n e=0 ∨ (src e ∈ s.reached ∧ dst e ∈ s.reached)

theorem test_scannedSafe {src dst : E → V} {n : E → ℕ} {L : Finset E}
    {score : ExploreState E V → E → ℕ} {s : ExploreState E V} {e : E}
    (hd : n e ≤ score s e) (hs : scannedSafe src dst n L s) :
    scannedSafe src dst n L (test src dst score s e) := by
  refine ⟨(Finset.erase_subset _ _).trans hs.1, ?_⟩
  intro f hf hfnot
  by_cases hfe : f=e
  · subst f
    by_cases h0 : score s e=0
    · exact Or.inl (Nat.eq_zero_of_le_zero (hd.trans h0.le))
    · exact Or.inr (by simp [test,h0])
  · have hprev : f ∉ s.untouched := fun hm => hfnot (Finset.mem_erase.mpr ⟨hfe,hm⟩)
    exact (hs.2 f hf hprev).imp_right fun hh =>
      ⟨test_reached_mono src dst score s e hh.1, test_reached_mono src dst score s e hh.2⟩

/-- Run up to the number of untouched labels. Choice is deterministic in the
sense of a fixed choice from the current pending set, independent of currents. -/
def explore (src dst : E → V) (score : ExploreState E V → E → ℕ) :
    ℕ → ExploreState E V → ExploreState E V
  | 0, s => s
  | fuel+1, s =>
    if h : (pending src dst s).Nonempty then
      explore src dst score fuel (test src dst score s h.choose)
    else s

theorem explore_reached_mono (src dst : E → V) (score : ExploreState E V → E → ℕ)
    (fuel : ℕ) (s : ExploreState E V) : s.reached ⊆ (explore src dst score fuel s).reached := by
  induction fuel generalizing s with
  | zero => exact Finset.Subset.refl _
  | succ fuel ih =>
    rw [explore]
    split
    · exact (test_reached_mono src dst score s _).trans (ih _)
    · exact Finset.Subset.refl _

theorem explore_scannedSafe {src dst : E → V} {n : E → ℕ} {L : Finset E}
    {score : ExploreState E V → E → ℕ} (hd : ∀ s e, n e ≤ score s e)
    (fuel : ℕ) {s : ExploreState E V} (hs : scannedSafe src dst n L s) :
    scannedSafe src dst n L (explore src dst score fuel s) := by
  induction fuel generalizing s with
  | zero => exact hs
  | succ fuel ih =>
    rw [explore]
    split
    · exact ih (test_scannedSafe (hd _ _) hs)
    · exact hs

theorem explore_terminal {src dst : E → V} {score : ExploreState E V → E → ℕ}
    {fuel : ℕ} {s : ExploreState E V} (hf : s.untouched.card ≤ fuel) :
    ¬ (pending src dst (explore src dst score fuel s)).Nonempty := by
  induction fuel generalizing s with
  | zero =>
    rw [explore]
    intro h
    have hx := pending_untouched h.choose_spec
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hf)
    exact Finset.notMem_empty _ (he ▸ hx)
  | succ fuel ih =>
    rw [explore]
    split
    · next h =>
      have hm : h.choose∈s.untouched := pending_untouched h.choose_spec
      refine ih ?_
      change (s.untouched.erase h.choose).card ≤ fuel
      rw [Finset.card_erase_of_mem hm]
      omega
    · assumption

theorem explore_no_open_cut {src dst : E → V} {n : E → ℕ} {L : Finset E}
    {score : ExploreState E V → E → ℕ} (hd : ∀ s e, n e ≤ score s e)
    {fuel : ℕ} {s : ExploreState E V} (hs : scannedSafe src dst n L s)
    (hf : s.untouched.card ≤ fuel) :
    ∀ e∈L,
    crosses (explore src dst score fuel s).reached (src e) (dst e) → n e=0 := by
  intro e he hcross
  have terminal := explore_terminal (src := src) (dst := dst) (score := score) hf
  have hsafe := explore_scannedSafe (src := src) (dst := dst) hd fuel hs
  have hn : e ∉ (explore src dst score fuel s).untouched := fun h =>
    terminal ⟨e,Finset.mem_filter.mpr ⟨h,hcross⟩⟩
  rcases hsafe.2 e he hn with hz|⟨ha,hb⟩
  · exact hz
  exact False.elim (hcross.elim (fun h => h.2 hb) (fun h => h.2 ha))

/-- In the actual downstairs two-source sector, the algorithm reaches the
target, even though the combined tests use independent upstairs currents. -/
theorem source_reached_by_explore [Fintype E] (src dst : E → V) (n : E → ℕ)
    {a b : V} (hsource : parity src dst (fun e => (n e : Parity))=endpointParity a b)
    (score : ExploreState E V → E → ℕ) (hd : ∀ s e, n e ≤ score s e) :
    b∈(explore src dst score (Fintype.card E) ⟨{a},univ⟩).reached := by
  let s : ExploreState E V := ⟨{a},univ⟩
  have initial : scannedSafe src dst n Finset.univ s :=
    ⟨Finset.Subset.refl _,fun e he h => False.elim (h he)⟩
  have done := explore_no_open_cut (src := src) (dst := dst) hd initial
    (fuel := Fintype.card E) (Finset.card_univ.le)
  have ha : a ∈ (explore src dst score (Fintype.card E) s).reached :=
    explore_reached_mono src dst score _ _ (Finset.mem_singleton_self a)
  by_contra hb
  obtain ⟨e,he,hp⟩ := positive_source_exit _ src dst n ha hb hsource
  exact (Nat.ne_of_gt hp) (done e (Finset.mem_univ _) he)

end SKCold.Current
end

#print axioms SKCold.Current.explore_terminal
#print axioms SKCold.Current.explore_no_open_cut
#print axioms SKCold.Current.source_reached_by_explore
