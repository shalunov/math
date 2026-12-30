import FirstJump.Estimates.Drift

/-! A clopen restriction is decided before the fresh sample at all large
depths. Uniform convergence is on the whole strip of (x,w). -/
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
noncomputable section
namespace FirstJump.Estimates

def Settled (P : Set Pair) (d : ℕ) : Prop :=
  ∀ r t t' : Tape, bits d t = bits d t' → ((r,t) ∈ P ↔ (r,t') ∈ P)

theorem settled_univ (d : ℕ) : Settled univ d :=
  fun _ _ _ _ => Iff.rfl

theorem shorten {d e : ℕ} (hle : d ≤ e) {t t' : Tape} (h : bits e t = bits e t') :
    bits d t = bits d t' := by
  funext i
  exact congrFun h ⟨i.val, i.isLt.trans_le hle⟩

theorem eventually_settled {P : Set Pair} (h : IsClopen P) : ∀ᶠ d in atTop, Settled P d := by
  let D (d : ℕ) : Set Ω := {o | o.1 ∈ P ∧ sample o ∉ P ∧ bits d o.1.2 = bits d o.2}
  have cl (d : ℕ) : IsClosed (D d) := by
    have b : Continuous (bits d) := continuous_pi fun i => continuous_apply i.val
    have s : Continuous sample := (continuous_fst.comp continuous_fst).prodMk continuous_snd
    exact (h.isClosed.preimage continuous_fst).inter ((h.compl.isClosed.preimage s).inter
      (isClosed_eq (b.comp (continuous_snd.comp continuous_fst)) (b.comp continuous_snd)))
  have emp : ∃ d, ¬ (D d).Nonempty := by
    by_contra! hne
    have de (d : ℕ) : D (d+1) ⊆ D d := fun _ e =>
      ⟨e.1,e.2.1,shorten (Nat.le_succ _) e.2.2⟩
    obtain ⟨⟨⟨r,t⟩,t'⟩,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      D de hne (cl 0).isCompact cl
    have hp' := mem_iInter.mp hp
    have eq : t = t' := funext fun i => congrFun (hp' (i+1)).2.2 ⟨i,Nat.lt_succ_self i⟩
    subst t'
    exact (hp' 0).2.1 (hp' 0).1
  obtain ⟨d,hd⟩ := emp
  filter_upwards [eventually_ge_atTop d] with e he
  intro r t t' eq
  exact ⟨fun h₁ => by_contra fun h₂ => hd ⟨((r,t),t'),h₁,h₂,shorten he eq⟩,
    fun h₂ => by_contra fun h₁ => hd ⟨((r,t'),t),h₂,h₁,shorten he eq.symm⟩⟩

theorem geometric_tail {F : ℕ → ℝ} {C : ℝ} (hn : 0 ≤ C) (D : ℕ)
    (h : ∀ d ≥ D, |F (d+1) - F d| ≤ C * half d) {d : ℕ} (hd : D ≤ d) :
    dist (F d) (F D) ≤ C * (2 * half D) := by
  suffices s : dist (F d) (F D) ≤ C * (2 * half D - 2 * half d) by
    exact s.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by have := half_pos d; positivity)) hn)
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    refine (dist_triangle _ (F d) _).trans ?_
    rw [Real.dist_eq (F (d+1)) (F d)]
    refine (add_le_add (h d hd) ih).trans ?_
    unfold half
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem uniform_limit {X : Type} {F : ℕ → X → ℝ} {C : ℝ} (hn : 0 ≤ C)
    (h : ∀ᶠ d in atTop, ∀ x, |F (d+1) x - F d x| ≤ C * half d) :
    TendstoUniformly F (fun x => limUnder atTop (fun d => F d x)) atTop := by
  have hc : UniformCauchySeqOn F atTop univ := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    have t : Tendsto (fun D => C * (2 * half D)) atTop (𝓝 0) := by
      simpa using (half_zero.const_mul 2).const_mul C
    obtain ⟨D,hD⟩ := ((t.eventually (gt_mem_nhds (div_pos hε (zero_lt_two : (0:ℝ) < 2)))).and
      (eventually_forall_ge_atTop.mpr h)).exists
    refine ⟨D,fun m hm n hn' x _ => ?_⟩
    have step (d) (hd : d ≥ D) := hD.2 d hd x
    refine lt_of_le_of_lt (dist_triangle_right _ _ (F D x)) ?_
    have b : C * (2 * half D) < ε / 2 := hD.1
    have a (d) (hd : d ≥ D) := geometric_tail (F := fun i => F i x) hn D step hd
    linarith [a m hm, a n hn']
  exact tendstoUniformlyOn_univ.mp (hc.tendstoUniformlyOn_of_tendsto fun _ hx =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hc.cauchySeq hx)))

end FirstJump.Estimates
