import S223Partition
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Slice
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}

theorem restricted_draw (f : M.sub F I) (a r : M.obj) :
    draw M F a (restrict M I r) = draw M F a r := by
  apply draw_congr
  intro j hj
  rw [restrict_at (f _ hj)]

theorem off_mask (ad : AD M) (c : CountableIn M I) (u : M.sub F I)
    (g : OneOutput M F G) (a : M.obj) :
    Typical M I (fun r => ∀ i, M.mem i I → ¬M.mem i F →
      ¬Cone M (X M a r i) (Output M F a G r)) := by
  obtain ⟨B,b,e⟩ := singleton_map g
  apply simultaneous_of_ad ad c c (fun i r => ¬ M.mem i F →
    ¬Cone M (X M a r i) (Output M F a G r)) (by unfold X row Output; cp223)
  intro i hi
  by_cases p : M.mem i F
  · exact typical_all (fun _ _ hp => (hp p).elim)
  have k := omitted_row (sections_of_ad M ad) c u (diff_spec _ _ _)
    ((diff_spec _ _ _ _).mpr ⟨hi,p⟩) a B b
  exact k.imp (fun r _ t _ => t _ ((e _ _ _).mpr rfl))

/-- Pull a reader on a finite factor back to all rows. The mask is
unchanged and every omitted translated degree is excluded simultaneously. -/
theorem lift_reader (ad : AD M) (c : CountableIn M I) (u : M.sub F I)
    (g : OneOutput M F G)
    (h : Typical M I (fun r => Output M I a Y r = Output M F a G r))
    (s : Reads M F K a G) : Reads M I K a Y := by
  obtain ⟨k,B,b⟩ := s
  refine ⟨⟨fun j hj => u j (k.1 _ hj),k.2⟩,B,?_⟩
  have p : Typical M I (fun r =>
      Exact M F K a (restrict M F r) (Output M F a G (restrict M F r)) ∧
      ∀ z, M.mem z (Output M K a B (restrict M F r)) ↔ z = Output M F a G (restrict M F r)) :=
    pull_null u b
  apply (typical_pair (typical_pair h p) (off_mask ad c u g a)).imp
  rintro r _ ⟨⟨e,l,w⟩,v⟩
  rw [e]
  unfold Output at l w
  rw [restricted_draw (fun _ t => t)] at l
  rw [restricted_draw k.1,restricted_draw (fun _ t => t)] at w
  refine ⟨fun i => ?_,w⟩
  by_cases hi : M.mem i F
  · have q := l i
    rw [X,restrict_at hi] at q
    rw [q,and_iff_right hi,and_iff_right (u i hi)]
    rfl
  exact ⟨fun a => (hi (k.1 _ a)).elim,fun b => (v i b.1 hi b.2).elim⟩

/-- The only use of real-list capture is on an internally finite head.
The original input itself may have infinitely many sites. -/
theorem countable_reader (ad : AD M) (s : FiniteSlices M) (c : CountableIn M I)
    (y : OneOutput M I Y) (a : M.obj) : ∃ K, Reads M I K a Y := by
  obtain ⟨F,G,h,g,u⟩ := fair_restriction ad c y a
  obtain ⟨K,B,b,v⟩ := singleton_reader (fair_facts_of_ad M ad) s
    (capture_finite h.2) (finite_countable h.2) g a
  exact ⟨K,lift_reader ad c h.1 g u ⟨b,B,v⟩⟩

end IU223FO.Slice
