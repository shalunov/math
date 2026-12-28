module
public import Transport
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI
variable {n k : ℕ} {V : Set (Point n)} {K : Type} [Field K] [Algebra ℂ K]
  {q : (Point n → ℂ) →ₐ[ℂ] K}

theorem cut_equation {z : Signals n → K} (u : Fin (n+1) ↪ Coord n) (s c : ℂ)
    (e : ℂ →+* K) (hes : e s = algebraMap ℂ K s)
    (hec : e c = pencil (fun i => z (raw (u i))) s) :
    ¬ Dominant (locus V e z) (fun p i => coords p (u i)) := by
  let P : MvPolynomial (Fin (n+1)) ℂ :=
    (∑ i, C (s^i.val) * X i) - C c
  have hP : eval₂Hom e (z ∘ raw) (rename u P) = 0 := by
    rw [reindex_eval]
    simp only [P,map_sub,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X',map_pow,hes,hec,
      pencil,Algebra.smul_def,Function.comp_apply,sub_self]
  intro hd
  have hall := hd _ (poly_eval P) (fun p hp => by
    have h := hp.2 _ hP
    rw [reindex_C] at h
    exact h)
  have h₀ := hall 0
  have h₁ := hall (fun i => if i = 0 then 1 else 0)
  simp [P] at h₀
  simp [P,h₀] at h₁

/-- Choose the hyperplane while fixing a countable family of coefficients. The
specialization protects every independent tuple of at most n signals. -/
theorem protected_cut [IsAlgClosed K] (hq : Generic V q)
    (u : Fin (n+1) ↪ Coord n) (hu : Dominant V (fun p i => coords p (u i)))
    (G : Set ℂ) (hG : G.Countable) :
    ∃ e : ℂ →+* K, Agree signals V (values q) e ∧ preserves n e (values q) ∧
      (∀ a ∈ G, e a = algebraMap ℂ K a) ∧
      ¬ Dominant (locus V e (values q)) (fun p i => coords p (u i)) := by
  classical
  let z := values q
  let J := Σ d : Fin (n+1), Fin d.val → Signals n
  let Y := fun j : J => z ∘ j.2
  obtain ⟨s,hs,ht⟩ := choose_parameter (ind_coords hq hu) (d := fun j : J => j.1.val)
    Y (fun j => Nat.le_of_lt_succ j.1.isLt)
  obtain ⟨D,hD,hg⟩ := record_equations hq signals
  obtain ⟨e,he,⟨c,hc⟩,hmem⟩ := shift_constants _ ((hD.insert s).union hG) hs
  have ha : Agree signals V z e := hg e (fun b hb => he b (Or.inl (Or.inr hb)))
  have hpres : preserves n e z := by
    intro d hd w hw
    exact move_independent (protected_tuple hw (ht ⟨⟨d,Nat.lt_succ_of_le hd⟩,w⟩)) hmem
  exact ⟨e, ha, hpres, fun a ha => he a (Or.inr ha),
    cut_equation u s c e (he s (Or.inl (mem_insert _ _))) hc⟩

/-- A single complex-linear cut protects every independent tuple of at
most n signals, including characters, simultaneously. -/
theorem cut_proof : Cut := by
  classical
  intro n hn V hv _ u hu
  apply with_generic hv.2.1
  intro K _ _ _ q hq
  obtain ⟨e, ha, hpres, _, hcut⟩ := protected_cut hq u hu ∅ countable_empty
  exact ⟨locus V e (values q),fun _ h => h.1,
    ⟨locus_closed hv.1 e (values q),locus_irred hv.1 ha,preserve_free hn hv hq ha hpres,
      preserve_rotund hv hq ha hpres⟩,hcut⟩

theorem small_subset {W : Set (Point n)} (h : W ⊆ V) (hs : Small V) : Small W := by
  rintro ⟨u,hu⟩
  exact hs ⟨u,fun f hf hz => hu f hf fun p hp => hz p (h hp)⟩

theorem slice_proof : Slice := by
  classical
  intro n hn V hv hs
  let J := Fin (n+1) ↪ Coord n
  let bad (W : Set (Point n)) (u : J) := Dominant W (fun p i => coords p (u i))
  have cut_all : ∀ s : Finset J, ∃ W ⊆ V, Hyp W ∧ ∀ u ∈ s, ¬ bad W u := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨V,Subset.rfl,hv,by simp⟩
    | @insert u s _ ih =>
      obtain ⟨W,hw,hW,hno⟩ := ih
      have step : ∃ U ⊆ W, Hyp U ∧ ¬bad U u := by
        by_cases h : bad W u
        · exact cut_proof n hn W hW (small_subset hw hs) u h
        · exact ⟨W,Subset.rfl,hW,h⟩
      obtain ⟨U,hu,hU,hn'⟩ := step
      refine ⟨U,hu.trans hw,hU,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact hn'
      · exact fun hb => hno j h fun f hf hz => hb f hf fun p hp => hz p (hu hp)
  obtain ⟨W,hw,hW,hno⟩ := cut_all Finset.univ
  have hd := hW.2.2.2 n hn le_rfl 1 (fun x => ⟨x,EAC.add_one x⟩)
  refine ⟨W,hw,hW,?_,?_⟩
  · simpa [ProjectDim,pairMap] using hd
  · rintro ⟨u,hu⟩
    exact hno u (Finset.mem_univ u) hu

theorem target_iff_fold : Target ↔ FoldCase := by
  constructor
  · rintro ht n hn V ⟨hc,hi,hf,hr⟩ _ hs
    exact ht n hn V hc hi hf hr hs
  · intro hf n hn V hc hi hfree hr hs
    obtain ⟨W,hw,hW,hd⟩ := slice_proof n hn V ⟨hc,hi,hfree,hr⟩ hs
    obtain ⟨x,hx⟩ := hf n hn W hW hd (small_subset hw hs)
    exact ⟨x,hw hx⟩
end EAC.ResultI
end
