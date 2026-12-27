import IU234Base

/-! Finite-stage simultaneous Baire fusion for the weighted arm of §2.3.4. -/
open Set Filter Topology
noncomputable section
namespace IU234

private theorem continuous_prefix (m : ℕ) (s : Tape) : Continuous (mix m s) := by
  refine continuous_pi fun i => ?_
  by_cases h : i < m
  · simpa only [mix, ite_eq_left h] using (continuous_const : Continuous fun _ : Tape => s i)
  · simpa only [mix, ite_eq_right h] using (continuous_apply i : Continuous fun t : Tape => t i)

/-- A dense test remains dense after overwriting finitely many coordinates. -/
private theorem dense_prefix {D : Set Tape} (d : Dense D) (m : ℕ) (s : Tape) :
    Dense (mix m s ⁻¹' D) := by
  refine dense_iff_inter_open.mpr ?_
  rintro W hW ⟨x, hx⟩
  have hO := (PiNat.isOpen_cylinder (fun _ => Bool) s m).inter
    (hW.preimage (continuous_prefix m x))
  have hfix : mix m x (mix m s x) = x := by
    funext i
    simp only [mix]
    split <;> rfl
  obtain ⟨y, hy, hys, hyx⟩ := d.exists_mem_open hO
    ⟨mix m s x, PiNat.mem_cylinder_iff.mpr (fun i hi => ite_eq_left hi),
      show mix m x (mix m s x) ∈ W by rwa [hfix]⟩
  refine ⟨mix m x y, hyx, ?_⟩
  have he : mix m s (mix m x y) = y := by
    funext i
    by_cases hi : i < m
    · exact (ite_eq_left hi).trans (PiNat.mem_cylinder_iff.mp hys i hi).symm
    · simp [mix, hi]
  show mix m s (mix m x y) ∈ D
  rwa [he]

private theorem tails_range (m : ℕ) (a : Tape → Tape) (D : Set Tape) :
    Tails m a D = ⋂ s : range a, mix m s.val ⁻¹' D := by
  ext t
  rw [mem_iInter]
  constructor
  · rintro ht ⟨_, x, rfl⟩
    exact ht x
  · exact fun ht x => ht ⟨a x, x, rfl⟩

private theorem tail_continuous {w : Weights} {u : ℕ → Reading w} {G : Set Tape}
    (hg : Good u G) (m : ℕ) (a : Tape → Tape) (s : range a) (r n : ℕ) :
    Continuous (fun t : Tails m a G => (u r).read (mix m s.val t.val) n) := by
  rcases s with ⟨_, x, rfl⟩
  exact (hg r n).comp_continuous ((continuous_prefix m (a x)).comp continuous_subtype_val)
    (fun t => t.property x)

private theorem shared_tail (w : Weights) (m : ℕ) (s s' t : Tape) :
    Ew w (mix m s t) (mix m s' t) := by
  refine summable_of_ne_finset_zero (s := Finset.range m) ?_
  intro i hi
  rw [Finset.mem_range] at hi
  simp [cost, mix, hi]

/-- The high-coordinate tests are closed on the relative tail space and exhaust it.
The chosen cylinder works simultaneously for every possible prefix and every row through k. -/
theorem filler {w : Weights} (u : ℕ → Reading w) (G U : Set Tape)
    (hG : IsGδ G) (dG : Dense G) (hU : IsOpen U) (dU : Dense U) (hg : Good u G)
    (k m : ℕ) (a : Tape → Tape) (ha : (Set.range a).Finite) (B : ℕ) :
    ∃ L N t, B < L ∧ m ≤ N ∧ Fit u G U k m a L N t := by
  let : Finite (range a) := ha.to_subtype
  let T := Tails m a G
  have hT : IsGδ T := by
    rw [show T = _ from tails_range m a G]
    exact IsGδ.iInter fun s => hG.preimage (continuous_prefix m s.val)
  have dT : Dense T := by
    rw [show T = _ from tails_range m a G]
    exact dense_iInter_of_Gδ (fun s => hG.preimage (continuous_prefix m s.val))
      fun s => dense_prefix dG m s.val
  have oU : IsOpen (Tails m a U) := by
    rw [tails_range]
    exact isOpen_iInter_of_finite fun s => hU.preimage (continuous_prefix m s.val)
  have eU : Dense (Tails m a U) := by
    rw [tails_range]
    exact dense_iInter_of_isOpen (fun s => hU.preimage (continuous_prefix m s.val))
      fun s => dense_prefix dU m s.val
  let : BaireSpace T := hT.baireSpace_of_dense dT
  let : Nonempty T := dT.nonempty.to_subtype
  let star : range a := ⟨a zero, zero, rfl⟩
  let F (l : ℕ) : Set T := {t | ∀ s : range a, ∀ r : Fin (k+1), ∀ n : ℕ, l ≤ n →
    (u r).d n (mix m s.val t.val) (mix m star.val t.val) ≤ eps k}
  have hF (l : ℕ) : IsClosed (F l) := by
    simp only [F, ofPred_forall]
    refine isClosed_iInter fun s => isClosed_iInter fun r => isClosed_iInter fun n =>
      isClosed_iInter fun _ => ?_
    exact isClosed_le ((tail_continuous hg m a s r n).dist
      (tail_continuous hg m a star r n)) continuous_const
  have cov : ⋃ l, F l = univ := by
    refine eq_univ_of_forall fun t => ?_
    have ev : ∀ᶠ n in atTop, ∀ s : range a, ∀ r : Fin (k+1),
        (u r).d n (mix m s.val t.val) (mix m star.val t.val) ≤ eps k := by
      refine eventually_all.mpr fun s => eventually_all.mpr fun r => ?_
      exact ((u r).hom _ _ (shared_tail w m s.val star.val t.val)).eventually
        (ge_mem_nhds (eps_pos k))
    obtain ⟨l, hl⟩ := eventually_atTop.1 ev
    exact mem_iUnion.mpr ⟨l, fun s r n hn => hl n hn s r⟩
  obtain ⟨l, v, hv⟩ := nonempty_interior_of_iUnion_of_closed hF cov
  let L := max l (B+1)
  obtain ⟨O, hO, eO⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior (F l)))
  obtain ⟨t, ⟨ht, tu⟩, to'⟩ := (Dense.inter_of_Gδ hT oU.isGδ dT eU).exists_mem_open hO
    ⟨v.val, show v ∈ Subtype.val ⁻¹' O by rwa [eO]⟩
  -- Control every low coordinate by a ball of half the prescribed diameter.
  let P : Set T := {z | ∀ s : range a, ∀ r : Fin (k+1), ∀ n : Fin L,
    (u r).d n (mix m s.val z.val) (mix m s.val t) < eps k / 2}
  have hP : IsOpen P := by
    simp only [P, ofPred_forall]
    refine isOpen_iInter_of_finite fun s => isOpen_iInter_of_finite fun r =>
      isOpen_iInter_of_finite fun n => ?_
    exact isOpen_lt ((tail_continuous hg m a s r n).dist continuous_const) continuous_const
  have tp : (⟨t, ht⟩ : T) ∈ P := by
    intro s r n
    simpa only [Reading.d, dist_self] using half_pos (eps_pos k)
  obtain ⟨W, hW, eW⟩ := isOpen_induced_iff.mp hP
  have tw : t ∈ W := show (⟨t, ht⟩ : T) ∈ Subtype.val ⁻¹' W by rwa [eW]
  obtain ⟨_, ⟨c, j, rfl⟩, tc, sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open
      (show t ∈ Tails m a U ∩ O ∩ W from ⟨⟨tu, to'⟩, tw⟩) ((oU.inter hO).inter hW)
  rw [← PiNat.mem_cylinder_iff_eq.mp tc] at sub
  have hz {z : Tape} (h : Ag (max m j) z t) : z ∈ Tails m a U ∩ O ∩ W :=
    sub (PiNat.mem_cylinder_iff.mpr fun i hi => h i (hi.trans_le (le_max_right _ _)))
  refine ⟨L, max m j, t, Nat.lt_of_succ_le (le_max_right _ _), le_max_left _ _,
    (fun _ h => (hz h).1.1), ?_, ?_⟩
  · intro z gz h x r hr n hn
    have zi : (⟨z, gz⟩ : T) ∈ interior (F l) := by
      rw [← eO]
      exact (hz h).1.2
    have zf : (⟨z, gz⟩ : T) ∈ F l := interior_subset zi
    exact zf ⟨a x, x, rfl⟩ ⟨r, Nat.lt_succ_of_le hr⟩ n ((le_max_left _ _).trans hn)
  · intro z gz h z' gz' h' x r hr n hn
    have inside {y : Tape} (gy : y ∈ T) (hy : Ag (max m j) y t) :
        (u r).d n (mix m (a x) y) (mix m (a x) t) < eps k / 2 := by
      have yp : (⟨y, gy⟩ : T) ∈ P := by
        rw [← eW]
        exact (hz hy).2
      exact yp ⟨a x, x, rfl⟩ ⟨r, Nat.lt_succ_of_le hr⟩ ⟨n, hn⟩
    refine (dist_triangle_right _ _ ((u r).read (mix m (a x) t) n)).trans ?_
    exact (add_le_add (inside gz h).le (inside gz' h').le).trans (le_of_eq (add_halves _))
end IU234
