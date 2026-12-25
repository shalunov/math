import IUShaniFilter

open Set Function Filter Topology
namespace InvariantsUniversality.ShaniFilter

def Both (s : Row) := ∀ b : Bool, {i | s i = b}.Infinite
abbrev Stream := {s : Row // Both s}
noncomputable def splitM (s : Row) (b : Bool) (m : Mat) : Mat :=
  m ∘ Nat.nth (fun i => s i = b)

private theorem bit (s : Row) (i : ℕ) : ∀ᶠ t in 𝓝 s, t i = s i :=
  (continuousAt_apply i s).eventually (show ∀ᶠ b in 𝓝 (s i), b = s i from
    mem_nhds_discrete.mpr rfl)

theorem generic_both : ∀ᶠ s in residual Row, Both s := by
  simp only [Both, Set.infinite_iff_exists_gt, eventually_countable_forall]
  intro b n
  apply residual_of_dense_open
  · apply isOpen_iff_mem_nhds.mpr
    rintro s ⟨i, hi, hn⟩
    exact (bit s i).mono fun _ ht => ⟨i, ht.trans hi, hn⟩
  · intro s
    refine mem_closure_of_tendsto (f := fun i => update s i b) (b := atTop) ?_ ?_
    · exact tendsto_pi_nhds.mpr fun j => tendsto_nhds_of_eventually_eq <|
        (eventually_gt_atTop j).mono fun _ hi => update_of_ne hi.ne b s
    · exact (eventually_gt_atTop n).mono fun i hi => ⟨i, by simp, hi⟩

/-- A coordinate is indexed by its bit and the number of earlier copies of that bit. -/
private noncomputable def rank (s : Stream) : ℕ ≃ Bool × ℕ where
  toFun i := (s.val i, Nat.count (fun j => s.val j = s.val i) i)
  invFun p := Nat.nth (fun i => s.val i = p.1) p.2
  left_inv i := Nat.nth_count (p := fun j => s.val j = s.val i) rfl
  right_inv p := by
    dsimp
    rw [Nat.nth_mem_of_infinite (s.property p.1), Nat.count_nth_of_infinite (s.property p.1)]

private theorem stable (s : Stream) (i : ℕ) : ∀ᶠ t in 𝓝 s, rank t i = rank s i := by
  have h : ∀ᶠ t in 𝓝 s, ∀ j ∈ Finset.range (i + 1), t.val j = s.val j :=
    (eventually_all_finset _).mpr fun j _ => continuous_subtype_val.continuousAt.eventually
      (bit s.val j)
  filter_upwards [h] with t ht
  simp only [rank, Equiv.coe_fn_mk, ht i (Finset.mem_range.mpr (Nat.lt_succ_self i)),
    Nat.count_eq_card_filter_range]
  congr 2
  exact Finset.filter_congr fun j hj => by rw [ht j (Finset.range_mono (Nat.le_succ i) hj)]

private theorem indexed {ι X : Type} [TopologicalSpace X] {a : Stream → ι}
    (ha : ∀ s, ∀ᶠ t in 𝓝 s, a t = a s) (f : ι → X → Row) (hf : ∀ i, Continuous (f i)) :
    Continuous fun z : Stream × X => f (a z.1) z.2 := by
  refine continuous_iff_continuousAt.mpr fun z =>
    ((hf (a z.1)).comp continuous_snd).continuousAt.congr ?_
  filter_upwards [continuous_fst.continuousAt.eventually (ha z.1)] with y hy
  exact congrArg (fun i => f i y.2) hy.symm

private def pick (p : Bool × ℕ) (m : Mat × Mat) : Row :=
  (if p.1 then m.2 else m.1) p.2

noncomputable def splitHomeo : Stream × Mat ≃ₜ Stream × Mat × Mat where
  toFun z := (z.1, splitM z.1.val false z.2, splitM z.1.val true z.2)
  invFun z := (z.1, fun i => pick (rank z.1 i) z.2)
  left_inv z := by
    have h (p : Bool × ℕ) :
        pick p (splitM z.1.val false z.2, splitM z.1.val true z.2) = z.2 ((rank z.1).symm p) := by
      rcases p with ⟨_ | _, _⟩ <;> rfl
    exact Prod.ext rfl (funext fun i =>
      (h (rank z.1 i)).trans (congrArg z.2 ((rank z.1).symm_apply_apply i)))
  right_inv z := by
    have h (p : Bool × ℕ) : pick (rank z.1 ((rank z.1).symm p)) z.2 = pick p z.2 := by
      rw [Equiv.apply_symm_apply]
    exact Prod.ext rfl (Prod.ext (funext fun i => h (false, i)) (funext fun i => h (true, i)))
  continuous_toFun := by
    have h (b : Bool) : Continuous fun z : Stream × Mat => splitM z.1.val b z.2 := by
      refine continuous_pi fun n => indexed (a := fun s => (rank s).symm (b, n)) ?_
        (fun i (m : Mat) => m i) continuous_apply
      intro s
      filter_upwards [stable s ((rank s).symm (b, n))] with t ht
      exact (rank t).symm_apply_eq.mpr (ht.trans ((rank s).apply_symm_apply _)).symm
    exact continuous_fst.prodMk ((h false).prodMk (h true))
  continuous_invFun := by
    refine continuous_fst.prodMk (continuous_pi fun i =>
      indexed (a := fun s => rank s i) (fun s => stable s i) pick ?_)
    rintro ⟨_ | _, j⟩
    · exact (continuous_apply j).comp continuous_fst
    · exact (continuous_apply j).comp continuous_snd

end InvariantsUniversality.ShaniFilter
