module
public import SuccessiveRootsLimitExact
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

@[expose] public section
universe u v w

namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical BigOperators InvariantsUniversality.LevelDivision InvariantsUniversality.LevelDivision.Code
open InvariantsUniversality.LevelDivision InvariantsUniversality.LevelDivision.Code
open MeasureTheory InvariantsUniversality.Coordinates
noncomputable section

scoped instance labelsOrder (S : Type*) [MeasurableSpace S] [StandardBorelSpace S] :
    LinearOrder (Labels S) :=
  LinearOrder.lift' (embeddingReal (Labels S)) (measurableEmbedding_embeddingReal _).injective

scoped instance labelsInhabited (S : Type*) [AddCommGroup S] : Inhabited (Labels S) :=
  ⟨fun _ => 0, default⟩

theorem labels_measurable_lt (S : Type*) [MeasurableSpace S] [StandardBorelSpace S] :
    MeasurableSet {p : Labels S × Labels S | p.1 < p.2} :=
  ((measurable_embeddingReal _).comp measurable_fst |>.prodMk
      ((measurable_embeddingReal _).comp measurable_snd))
    (measurableSet_lt measurable_fst measurable_snd : MeasurableSet {p : ℝ × ℝ | p.1 < p.2})

theorem zsmul_measurable_of_add_neg {S : Type*} [AddCommGroup S] [MeasurableSpace S]
    (ha : Measurable (fun x : S × S => x.1 + x.2)) (hn : Measurable (fun x : S => -x)) :
    Measurable (fun p : ℤ × S => p.1 • p.2) := by
  have hnat (n : ℕ) : Measurable (fun s : S => n • s) := by
    induction n with
    | zero => simp only [zero_nsmul]; exact measurable_const
    | succ n ih =>
      simpa only [succ_nsmul,Function.comp_def,id_eq] using ha.comp (ih.prodMk measurable_id)
  have hz (z : ℤ) : Measurable (fun s : S => z • s) := by
    cases z with
    | ofNat n => simpa only [Int.ofNat_eq_natCast,natCast_zsmul] using hnat n
    | negSucc n =>
      change Measurable (fun s : S => (-((n+1 : ℕ) : ℤ)) • s)
      simpa only [neg_zsmul,natCast_zsmul,Function.comp_def] using hn.comp (hnat (n+1))
  exact measurable_countable_cases _ measurable_fst _ (fun i => (hz i).comp measurable_snd)

theorem measurable_finset_sum_of_add {S P I : Type*} [AddCommMonoid S] [MeasurableSpace S]
    [MeasurableSpace P] (ha : Measurable (fun x : S × S => x.1 + x.2))
    (s : Finset I) (f : I → P → S) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun p => ∑ i ∈ s, f i p) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact measurable_const
  | insert a s ha' ih =>
    simp only [Finset.sum_insert ha']
    exact ha.comp ((hf a (Finset.mem_insert_self _ _)).prodMk
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

theorem defect_measurable {S : Type*} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S]
    (ha : Measurable (fun x : S × S => x.1 + x.2)) (hn : Measurable (fun x : S => -x))
    (n : ℕ) : Measurable (defect S n : Free S → S) := by
  let r (a : Free S) : Raw (Labels S) ℤ := (canonicalCode a).val
  have hr : Measurable r := measurable_subtype_coe.comp canonicalCode_measurable
  let f (k : ℕ) (q : Raw (Labels S) ℤ) : S :=
    ∑ i : Fin k, (q.2 i.val).2 • (q.2 i.val).1.1 n
  have hf (k : ℕ) : Measurable (f k) := by
    apply measurable_finset_sum_of_add ha
    intro i _
    have h₁ : Measurable (fun q : Raw (Labels S) ℤ => (q.2 i.val).1.1 n) :=
      (measurable_pi_apply n).comp (rawEntry_measurable i.val).fst.fst
    exact (zsmul_measurable_of_add_neg ha hn).comp ((rawEntry_measurable i.val).snd.prodMk h₁)
  have he (a : Free S) : defect S n a = f (r a).1 (r a) := by
    conv_lhs => rw [← pack_canonicalCode a]
    change defect S n (pack (r a)) = _
    unfold pack f
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact assemble_single _ _ _
  change Measurable (fun a : Free S => defect S n a)
  simp_rw [he]
  exact (measurable_countable_cases _ measurable_fst f hf).comp hr

theorem stageAdd_measurable {S : Type*} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S]
    (ha : Measurable (fun x : S × S => x.1 + x.2)) :
    Measurable (fun q : Stage S × Stage S => q.1 + q.2) := by
  exact (ha.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    ((codedFinsupp_add_measurable (labels_measurable_lt S)).comp
      (measurable_fst.snd.prodMk measurable_snd.snd))

theorem stageNeg_measurable {S : Type*} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S]
    (hn : Measurable (fun x : S => -x)) :
    Measurable (fun q : Stage S => -q) := by
  have h := (codedFinsupp_zsmul_measurable (labels_measurable_lt S) (C:=ℤ)).comp
    ((measurable_const (a:=(-1 : ℤ))).prodMk (measurable_snd : Measurable (Prod.snd : Stage S → _)))
  change Measurable (fun q : Stage S => (-q.1,-q.2))
  simpa only [Function.comp_def, neg_one_zsmul] using (hn.comp measurable_fst).prodMk h

theorem nextStage_measurable {S : Type*} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S]
    (ha : Measurable (fun x : S × S => x.1 + x.2)) (hn : Measurable (fun x : S => -x)) (n : ℕ) :
    Measurable (nextStage S n : Stage S → Stage S) := by
  have h := (codedFinsupp_zsmul_measurable (labels_measurable_lt S) (C:=ℤ)).comp
    ((measurable_const (a:=((n+2 : ℕ) : ℤ))).prodMk (measurable_snd : Measurable (Prod.snd : Stage S → _)))
  change Measurable (fun a : Stage S => (a.1 + defect S n a.2, (n+2) • a.2))
  exact (ha.comp (measurable_fst.prodMk ((defect_measurable ha hn n).comp measurable_snd))).prodMk
    (by simpa only [Function.comp_def,natCast_zsmul] using h)

theorem advanceSteps_measurable {S : Type*} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S]
    (ha : Measurable (fun x : S × S => x.1 + x.2)) (hn : Measurable (fun x : S => -x)) (n k : ℕ) :
    Measurable (advanceSteps S n k : Stage S → Stage S) := by
  induction k with
  | zero => exact measurable_id
  | succ k ih => exact (nextStage_measurable ha hn (n+k)).comp ih

theorem stageMap_measurable {S : Type*} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S]
    (ha : Measurable (fun x : S × S => x.1 + x.2)) (hn : Measurable (fun x : S => -x))
    {n m : ℕ} (h : n ≤ m) : Measurable (stageMap S n m h : Stage S → Stage S) :=
  advanceSteps_measurable ha hn n (m-n)

end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.stageMap_measurable
