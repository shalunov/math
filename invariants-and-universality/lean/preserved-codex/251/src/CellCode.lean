import Base

/-! Least-Supports, lines 1202–1204. Store a standard Borel parameter and
the old contents of one cell in a single binary sequence. -/

open Filter Function

namespace LS.IdealPrime

variable {J : Type} {D : Type*} [MeasurableSpace D] [StandardBorelSpace D]

/-- Code the pair by membership in a countable generating sequence. -/
noncomputable def tapeCode (p : (ℕ → ZMod 2) × D) : ℕ → ZMod 2 :=
  fun n => finTwoEquiv.symm (MeasurableSpace.mapNatBool _ p n)

theorem tapeCode_embedding (D : Type*) [MeasurableSpace D] [StandardBorelSpace D] :
    MeasurableEmbedding (tapeCode (D := D)) := by
  have hm : Measurable (tapeCode (D := D)) := by
    apply Measurable.of_eval
    intro n
    exact (measurable_of_countable (finTwoEquiv.symm : Bool → ZMod 2)).comp
      ((measurable_pi_apply n).comp (MeasurableSpace.measurable_mapNatBool _))
  apply hm.measurableEmbedding
  intro p q h
  apply MeasurableSpace.injective_mapNatBool _
  funext n
  exact finTwoEquiv.symm.injective (congrFun h n)

/-- Replace only cell `c`. No distinguished element of the parameter space is used. -/
noncomputable def writeCell (c : J × ℕ) (z : X J × D) : X J := by
  classical
  exact fun b => if b = c then tapeCode (z.1 c,z.2) else z.1 b

theorem writeCell_at (c : J × ℕ) (z : X J × D) :
    writeCell c z c = tapeCode (z.1 c,z.2) := by
  simp [writeCell]

theorem writeCell_off (c : J × ℕ) (z : X J × D) (b : J × ℕ) (hb : b ≠ c) :
    writeCell c z b = z.1 b := by
  simp [writeCell,hb]

theorem writeCell_embedding [Countable J] (c : J × ℕ)
    (D : Type*) [MeasurableSpace D] [StandardBorelSpace D] :
    MeasurableEmbedding (writeCell (D := D) c) := by
  have hm : Measurable (writeCell (D := D) c) := by
    apply Measurable.of_eval
    intro b
    by_cases h : b = c
    · subst b
      simp only [writeCell_at]
      exact (tapeCode_embedding D).measurable.comp
        (((measurable_pi_apply c).comp measurable_fst).prodMk measurable_snd)
    · simp only [writeCell_off c _ b h]
      exact (measurable_pi_apply b).comp measurable_fst
  apply hm.measurableEmbedding
  intro z w h
  have he := congrFun h c
  rw [writeCell_at,writeCell_at] at he
  have hp := (tapeCode_embedding D).injective he
  obtain ⟨hc,hd⟩ := Prod.mk.inj hp
  refine Prod.ext ?_ hd
  funext b
  by_cases hb : b = c
  · subst b
    exact hc
  · exact (writeCell_off c z b hb).symm.trans ((congrFun h b).trans (writeCell_off c w b hb))

theorem writeCell_related (c : J × ℕ) (z : X J × D) :
    P (writeCell c z) z.1 := by
  intro j
  filter_upwards [eventually_gt_atTop c.2] with m hm
  exact writeCell_off c z (j,m) fun he => hm.ne' (congrArg Prod.snd he)

theorem cell_code {J : Type} [Countable J] (c : J × ℕ) (D : Type*)
    [MeasurableSpace D] [StandardBorelSpace D] :
    ∃ e : X J × D → X J, MeasurableEmbedding e ∧
      (∀ z b, b ≠ c → e z b = z.1 b) ∧ (∀ z, P (e z) z.1) :=
  ⟨writeCell c,writeCell_embedding c D,writeCell_off c,writeCell_related c⟩

end LS.IdealPrime
