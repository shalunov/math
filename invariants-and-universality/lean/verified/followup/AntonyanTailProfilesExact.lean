module
public import AntonyanFlipPathLowerExact

@[expose] public section
open Set Function Filter Metric TopologicalSpace
open scoped Topology Classical
universe u
namespace IU.FixedGroupHosts
noncomputable section

def profileScale (n : ℕ) : ℝ := (1/2 : ℝ)^n

theorem profileScale_pos (n : ℕ) : 0 < profileScale n := pow_pos (by norm_num) _

theorem profileScale_tendsto : Tendsto profileScale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def TailProfiles (m : ℕ → ℕ) : Set (FlipGroup → unitInterval) :=
  {a | ∀ n s t, tailGroup (m n) (s-t) → dist (a s) (a t) ≤ profileScale n}

abbrev TailProfile (m : ℕ → ℕ) := ↥(TailProfiles m)

theorem TailProfiles_closed (m : ℕ → ℕ) : IsClosed (TailProfiles m) := by
  have he : TailProfiles m = ⋂ n : ℕ, ⋂ s : FlipGroup, ⋂ t : FlipGroup,
      ⋂ (_ : tailGroup (m n) (s-t)), {a | dist (a s) (a t) ≤ profileScale n} := by
    ext a
    simp only [TailProfiles,Set.mem_ofPred_eq,Set.mem_iInter]
  rw [he]
  exact isClosed_iInter fun n => isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le ((continuous_apply s).dist (continuous_apply t)) continuous_const

instance tailProfileCompact (m : ℕ → ℕ) : CompactSpace (TailProfile m) :=
  isCompact_iff_compactSpace.mp (TailProfiles_closed m).isCompact

theorem tailGroup_difference_neighborhood (m : ℕ) (g : FlipGroup) :
    {h | tailGroup m (h-g)} ∈ 𝓝 g := by
  have H : ∀ᶠ h in 𝓝 g, ∀ n ∈ Finset.range m, h n = g n := by
    apply (eventually_all_finset _).mpr
    intro n _
    have hc : Continuous fun h : FlipGroup => h n := continuous_apply n
    exact (hc.continuousAt (x:=g)).eventually ((isOpen_discrete {g n}).mem_nhds (Set.mem_singleton _))
  filter_upwards [H] with x hx
  intro n hn
  change x n - g n = 0
  rw [hx n (Finset.mem_range.mpr hn),sub_self]

theorem tailProfile_function_continuous (m : ℕ → ℕ) (a : TailProfile m) :
    Continuous a.val := by
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (profileScale_tendsto.eventually (gt_mem_nhds hε)).exists
  filter_upwards [tailGroup_difference_neighborhood (m n) g] with h hh
  exact (a.property n h g hh).trans_lt hn

theorem tailProfile_has_dense_countable (m : ℕ → ℕ) :
    ∃ (D : Set FlipGroup), D.Countable ∧ Dense D ∧
      Function.Injective (fun a : TailProfile m => fun s : D => a.val s.val) := by
  obtain ⟨D,hD,hDense⟩ := TopologicalSpace.exists_countable_dense FlipGroup
  refine ⟨D,hD,hDense,?_⟩
  intro a b he
  apply Subtype.ext
  have H : D ⊆ {s : FlipGroup | a.val s = b.val s} :=
    fun s hs => congrFun he ⟨s,hs⟩
  funext s
  exact closure_minimal H (isClosed_eq (tailProfile_function_continuous m a)
    (tailProfile_function_continuous m b)) (hDense s)

instance tailProfileMetrizable (m : ℕ → ℕ) : MetrizableSpace (TailProfile m) := by
  obtain ⟨D,hD,_hDense,hf⟩ := tailProfile_has_dense_countable m
  let _ : Countable D := hD.to_subtype
  let j (a : TailProfile m) (s : D) := a.val s.val
  have hj : Continuous j := continuous_pi fun s => (continuous_apply s.val).comp continuous_subtype_val
  exact (hj.isClosedEmbedding hf).isEmbedding.metrizableSpace

def tailProfileShift (m : ℕ → ℕ) (g : FlipGroup) (a : TailProfile m) : TailProfile m :=
  ⟨fun s => a.val (s+g),fun n s t hh => a.property n (s+g) (t+g) (by simpa using hh)⟩

theorem tailProfileShift_apply (m : ℕ → ℕ) (g : FlipGroup) (a : TailProfile m) (s : FlipGroup) :
    (tailProfileShift m g a).val s = a.val (s+g) := rfl

theorem tailProfile_action_continuous (m : ℕ → ℕ) :
    Continuous fun p : FlipGroup × TailProfile m => tailProfileShift m p.1 p.2 := by
  have h : Continuous fun p : FlipGroup × TailProfile m => fun s => p.2.val (s+p.1) := by
    apply continuous_pi
    intro s
    apply continuous_iff_continuousAt.mpr
    rintro ⟨g,a⟩
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := (profileScale_tendsto.eventually (gt_mem_nhds (half_pos hε))).exists
    have ht : ∀ᶠ p : FlipGroup × TailProfile m in 𝓝 (g,a), tailGroup (m n) (p.1-g) :=
      (continuous_fst.continuousAt : ContinuousAt (Prod.fst : FlipGroup × TailProfile m → FlipGroup) (g,a)).eventually
        (tailGroup_difference_neighborhood (m n) g)
    have hc : Continuous fun p : FlipGroup × TailProfile m => p.2.val (s+g) :=
      (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
    have hC : ∀ᶠ p : FlipGroup × TailProfile m in 𝓝 (g,a),
        dist (p.2.val (s+g)) (a.val (s+g)) < ε/2 :=
      Metric.tendsto_nhds.mp (hc.continuousAt (x := (g,a))) _ (half_pos hε)
    filter_upwards [ht,hC] with p hp hpc
    have hd := p.2.property n (s+p.1) (s+g) (by simpa using hp)
    linarith [dist_triangle (p.2.val (s+p.1)) (p.2.val (s+g)) (a.val (s+g))]
  exact h.subtype_mk _

def profileAction (m : ℕ → ℕ) : FixedAction (TailProfile m) where
  act := tailProfileShift m
  continuity := tailProfile_action_continuous m
  zero_act := by
    intro a
    apply Subtype.ext
    funext s
    exact congrArg a.val (add_zero s)
  add_act := by
    intro g h a
    apply Subtype.ext
    funext s
    exact congrArg a.val (add_assoc s g h).symm

def profileZero (m : ℕ → ℕ) : TailProfile m :=
  ⟨fun _ => 0,fun n _ _ _ => by simpa only [dist_self] using (profileScale_pos n).le⟩

theorem profileZero_fixed (m : ℕ → ℕ) (g : FlipGroup) : (profileAction m).act g (profileZero m) = profileZero m := rfl

theorem scalarProfile_exists {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (A : FixedAction X) (u : C(X,unitInterval)) :
    ∃ m : ℕ → ℕ, ∀ n g, tailGroup (m n) g → ∀ y, dist (u (A.act g y)) (u y) ≤ profileScale n := by
  choose m hm using fun n : ℕ => compact_scalar_tail A u (profileScale n) (profileScale_pos n)
  exact ⟨m,hm⟩

def scalarProfile {X : Type u} [TopologicalSpace X]
    (A : FixedAction X) (u : C(X,unitInterval)) (m : ℕ → ℕ)
    (hm : ∀ n g, tailGroup (m n) g → ∀ y, dist (u (A.act g y)) (u y) ≤ profileScale n) :
    X → TailProfile m :=
  fun x => ⟨fun t => u (A.act t x),fun n s t h => by
    have hp := hm n (s-t) h (A.act t x)
    rwa [← A.add_act,sub_add_cancel] at hp⟩

theorem scalarProfile_continuous {X : Type u} [TopologicalSpace X]
    (A : FixedAction X) (u : C(X,unitInterval)) (m : ℕ → ℕ)
    (hm : ∀ n g, tailGroup (m n) g → ∀ y, dist (u (A.act g y)) (u y) ≤ profileScale n) :
    Continuous (scalarProfile A u m hm) :=
  (continuous_pi fun t => u.continuous.comp
    (A.continuity.comp (show Continuous (fun x : X => (t,x)) from continuous_const.prodMk continuous_id))).subtype_mk _

theorem scalarProfile_equivariant {X : Type u} [TopologicalSpace X]
    (A : FixedAction X) (u : C(X,unitInterval)) (m : ℕ → ℕ)
    (hm : ∀ n g, tailGroup (m n) g → ∀ y, dist (u (A.act g y)) (u y) ≤ profileScale n)
    (g : FlipGroup) (x : X) :
    scalarProfile A u m hm (A.act g x) = (profileAction m).act g (scalarProfile A u m hm x) := by
  apply Subtype.ext
  funext s
  exact congrArg u (A.add_act s g x).symm

theorem scalarProfile_zero_evaluation {X : Type u} [TopologicalSpace X]
    (A : FixedAction X) (u : C(X,unitInterval)) (m : ℕ → ℕ)
    (hm : ∀ n g, tailGroup (m n) g → ∀ y, dist (u (A.act g y)) (u y) ≤ profileScale n) (x : X) :
    (scalarProfile A u m hm x).val 0 = u x := congrArg u (A.zero_act x)

#print axioms scalarProfile_continuous
#print axioms tailProfile_action_continuous
end
end IU.FixedGroupHosts
