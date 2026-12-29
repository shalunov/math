import RR.Pullback
import RR.Saturation
import RR.Separation
open MeasureTheory Set Filter
open scoped ENNReal Classical symmDiff
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor rawXor_translate_cont)
open InvariantsUniversality.InvariantChoice.FiniteHead
open RR.Enum RR.Transport RR.Slice
namespace RR.Separation
noncomputable section

def overwrite (n : ℕ) (p : Tape × Tape) : Tape := fun i => if i < n then p.1 i else p.2 i

theorem overwrite_preserves (n : ℕ) :
    MeasurePreserving (overwrite n) (fairHaar.prod fairHaar) fairHaar := by
  have h : Measurable (overwrite n) := by
    apply Measurable.of_eval
    intro i
    by_cases v : i < n
    · simpa only [Function.comp_def,overwrite,v,ite_true] using (measurable_pi_apply i).comp
        (measurable_fst (α:=Tape) (β:=Tape))
    simpa only [Function.comp_def,overwrite,v,ite_false] using (measurable_pi_apply i).comp
      (measurable_snd (α:=Tape) (β:=Tape))
  refine ⟨h,?_⟩
  apply finite_flip_probability_eq_fairHaar
  intro g _
  have d := (rawXor_translate_cont g).measurable
  have t : (rawXor g ∘ overwrite n) = overwrite n ∘ Prod.map (rawXor g) (rawXor g) := by
    funext p i
    by_cases u : i < n <;> simp [overwrite,rawXor,u]
  have a : fairHaar.map (rawXor g) = fairHaar := InvariantsUniversality.JPCube.fairHaar_translate _
  rw [Measure.map_map d h,t,← Measure.map_map h (d.prodMap d),
      ← Measure.map_prod_map _ _ d d,a]

theorem amplify {S : Set Tape} (h : MeasurableSet S) (p : 0 < fairHaar S) :
    ∃ (n : ℕ) (a : Tape), fairHaar.real {r | overwrite n (a,r) ∉ S} < 1/10 := by
  have t : 0 < fairHaar.real S := ENNReal.toReal_pos p.ne' (measure_ne_top _ _)
  obtain ⟨n,C,u,l⟩ := finite_read_approximates_borel_event h
    (show 0 < fairHaar.real S/20 by positivity)
  have lt : fairHaar.real (S ∆ C) < fairHaar.real S/20 := by
    have b := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr l
    rwa [ENNReal.toReal_ofReal (by positivity)] at b
  have c := (prefixDetermined_open u).measurableSet
  have low : fairHaar.real S ≤ fairHaar.real C + fairHaar.real (S ∆ C) :=
    (measureReal_mono (show S ⊆ C ∪ (S ∆ C) from fun x hx =>
      or_iff_not_imp_left.mpr fun y => .inl ⟨hx,y⟩)).trans (measureReal_union_le _ _)
  let B := overwrite n ⁻¹' (C \ S)
  have v := overwrite_preserves n
  have m : MeasurableSet B := (c.diff h).preimage v.measurable
  by_contra! d
  have q : (∫⁻ a, C.indicator (fun _ => ENNReal.ofReal (1/10)) a ∂fairHaar) ≤
      (fairHaar.prod fairHaar) B := by
    rw [Measure.prod_apply m]
    apply lintegral_mono
    intro a
    by_cases z : a ∈ C
    · rw [Set.indicator_of_mem z]
      have e := d n a
      have b : {r | overwrite n (a,r) ∉ S} ⊆ Prod.mk a ⁻¹' B := by
        intro r hr
        exact ⟨(u a _ (fun i hi => by simp [overwrite,hi])).mp z,hr⟩
      exact (ENNReal.ofReal_le_ofReal e).trans (by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact measure_mono b)
    rw [Set.indicator_of_notMem z]
    exact zero_le
  rw [lintegral_indicator c, setLIntegral_const] at q
  have b : (fairHaar.prod fairHaar) B = fairHaar (C \ S) :=
    v.measure_preimage (c.diff h).nullMeasurableSet
  rw [b] at q
  have f := ENNReal.toReal_mono (measure_ne_top _ _) q
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at f
  have a := measureReal_mono (μ:=fairHaar) (show C \ S ⊆ S ∆ C from fun _ hx => Or.inr hx)
  unfold Measure.real at *
  linarith
end
end RR.Separation

namespace RR.Separation
noncomputable section

def patch (n m : ℕ) (X : Record) : Record := {p |
  (p.unpair.1 < n ∧ p.unpair.2 = tapeNat m.testBit p.unpair.1) ∨
  (¬ p.unpair.1 < n ∧ p ∈ X)}

theorem patch_op (n m : ℕ) : Operator (patch n m) :=
  ((test_check fun _ => Check.lt .left (.const n)).and
    (test_check fun _ => Check.eq .right (digit_r (.const m) .left))).or
    ((test_check fun _ => (Check.lt .left (.const n)).not).and
    (test_mem fun _ => .id))

theorem patch_exact (n : ℕ) (a : Tape) :
    ∃ P, Operator P ∧ ∀ X r, P (columns X (graph r)) =
      columns X (graph (overwrite n (a,r))) := by
  obtain ⟨m,_,h⟩ := bit_cover a n
  refine ⟨_,Universal.columns_op (Universal.proj_op 0)
    ((patch_op n m).comp (Universal.proj_op 1)),fun X r => ?_⟩
  simp only [Universal.left,Universal.right]
  congr 1
  ext i
  by_cases l : i.unpair.1 < n
  · simp [patch,graph,overwrite,tapeNat,l,h _ l]
  simp [patch,graph,overwrite,tapeNat,l,le_of_not_gt l]

theorem fix_pair {A B C : Tape → Record} (p : 0 < fairHaar {r |
    Reduces (A r) (B r) ∧ Reduces (C r) (A r)}) :
    ∃ F G, Operator F ∧ Operator G ∧
      0 < fairHaar {r | F (B r) = A r ∧ G (A r) = C r} := by
  by_contra! hn
  let S (i j : ℕ) := {r | Operator (decode i) ∧ Operator (decode j) ∧
      decode i (B r) = A r ∧ decode j (A r) = C r}
  have t (i j : ℕ) : fairHaar (S i j) = 0 := by
    by_cases hi : Operator (decode i)
    · by_cases hj : Operator (decode j)
      · simpa [S,hi,hj] using nonpos_iff_eq_zero.mp (hn _ _ hi hj)
      simp [S,hj]
    simp [S,hi]
  have sub : {r | Reduces (A r) (B r) ∧ Reduces (C r) (A r)} ⊆ ⋃ i, ⋃ j, S i j := by
    rintro r ⟨⟨F,f,g⟩,G,u,v⟩
    obtain ⟨i,rfl⟩ := numbered f
    obtain ⟨j,rfl⟩ := numbered u
    exact mem_iUnion₂.mpr ⟨i,j,f,u,g,v⟩
  exact p.ne' (measure_mono_null sub (measure_iUnion_null fun i => measure_iUnion_null (t i)))

theorem fixed_good {x : Tape → Tape} (m : Measurable x) {E : Record}
    (p : 0 < fairHaar {r | Reduces (graph (x r)) (columns E (graph r)) ∧
      Reduces E (graph (x r))}) :
    ∃ Θ Ψ, Operator Θ ∧ Operator Ψ ∧ Good Θ Ψ E := by
  obtain ⟨F,G,f,g,h⟩ := fix_pair (A:=fun r => graph (x r))
    (B:=fun r => columns E (graph r)) (C:=fun _ => E) p
  have b := graph_obs m
  have c : Observable (fun _ => E) := fun _ => measurableSet_const _
  obtain ⟨n,a,t⟩ := amplify ((equal_obs ((columns_obs E).run f) b).inter
    (equal_obs (b.run g) c)) h
  obtain ⟨P,u,v⟩ := patch_exact n a
  refine ⟨_,G,f.comp u,g,lt_of_le_of_lt (measureReal_mono ?_) t⟩
  intro r hr l
  exact hr ⟨x (overwrite n (a,r)),by dsimp only; rw [v]; exact l.1,l.2⟩

theorem slice_good {a : Cube.Point} {f : Tape → Tape} {E : Record} (m : Measurable f)
    (p : 0 < fairHaar (recovers a f E)) :
    ∃ Θ Ψ, Operator Θ ∧ Operator Ψ ∧ Good Θ Ψ E :=
  fixed_good (lifted_measurable a m) p
end
end RR.Separation
