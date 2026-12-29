import RR.Cancellation
open MeasureTheory Set Filter
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor rawXor_add_cancel rawXor_translate_cont)
open InvariantsUniversality.Chapter8.UltrafilterRepresentation (finite_flip_zero_one)
open RR.Enum RR.Transport
namespace RR.Slice
noncomputable section

def Observable (F : Tape → Record) := ∀ i, MeasurableSet {r | i ∈ F r}

theorem graph_obs {u : Tape → Tape} (h : Measurable u) : Observable (fun r => graph (u r)) := by
  intro i
  exact ((Set.to_countable {b : Bool | i.unpair.2 = b.toNat}).measurableSet).preimage
    ((measurable_pi_apply i.unpair.1).comp h)

theorem measurableSet_const (p : Prop) : MeasurableSet {_r : Tape | p} := by
  by_cases h : p <;> simp [h]

theorem columns_obs (E : Record) : Observable (fun r => columns E (graph r)) := by
  intro i
  exact (measurableSet_const _).union ((measurableSet_const _).inter
    (graph_obs measurable_id i.unpair.2))

theorem Observable.run {F : Record → Record} {A : Tape → Record}
    (m : Observable A) (h : Operator F) : Observable (fun r => F (A r)) := by
  obtain ⟨T,_,e⟩ := (listed_iff _).mpr h
  intro i
  simp only [e,Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro d
  refine (measurableSet_const (T (Nat.pair d i))).inter (show MeasurableSet {r | mask d ⊆ A r} from ?_)
  simp only [subset_def,Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => m j

theorem equal_obs {A B : Tape → Record} (a : Observable A) (b : Observable B) :
    MeasurableSet {r | A r = B r} := by
  have e : {r | A r = B r} = ⋂ j, ({r | j ∈ A r} ∩ {r | j ∈ B r}) ∪
      ({r | j ∈ A r}ᶜ ∩ {r | j ∈ B r}ᶜ) := by
    ext r
    simp only [mem_ofPred_eq,mem_iInter,mem_union,mem_inter_iff,mem_compl_iff]
    rw [Set.ext_iff]
    exact forall_congr' fun _ => by tauto
  rw [e]
  exact MeasurableSet.iInter fun j => ((a j).inter (b j)).union ((a j).compl.inter (b j).compl)

theorem reduction_obs {A B : Tape → Record} (a : Observable A) (b : Observable B) :
    MeasurableSet {r | Reduces (A r) (B r)} := by
  have e : {r | Reduces (A r) (B r)} =
      ⋃ n, {r | Operator (decode n) ∧ decode n (B r) = A r} := by
    ext r
    rw [mem_iUnion]
    constructor
    · rintro ⟨F,h,p⟩
      obtain ⟨n,rfl⟩ := numbered h
      exact ⟨n,h,p⟩
    exact fun ⟨n,h,p⟩ => ⟨_,h,p⟩
  rw [e]
  apply MeasurableSet.iUnion
  intro n
  by_cases h : Operator (decode n)
  · simp only [h,true_and]
    exact equal_obs (b.run h) a
  simp [h]

theorem short (n : ℕ) : ∃ k, ∀ i ≥ k, n.testBit i = false :=
  ⟨n,fun _ h => Bool.eq_false_iff.mpr fun u => (bit_bound u).not_ge h⟩

theorem encode {x : Tape} (h : ∃ n, ∀ i ≥ n, x i = false) : ∃ m : ℕ, m.testBit = x := by
  obtain ⟨n,h⟩ := h
  obtain ⟨m,b,e⟩ := bit_cover x n
  refine ⟨m,funext fun i => ?_⟩
  rcases lt_or_ge i n with t|t
  · exact e i t
  rw [h i t]
  exact Nat.testBit_lt_two_pow (b.trans_le (Nat.pow_le_pow_right (by decide) t))

theorem saturation {S : Set Tape} (h : MeasurableSet S) (p : 0 < fairHaar S) :
    ∀ᵐ r ∂fairHaar, ∃ n : ℕ, rawXor n.testBit r ∈ S := by
  let D := ⋃ n : ℕ, rawXor n.testBit ⁻¹' S
  have d : MeasurableSet D := MeasurableSet.iUnion fun _ =>
    h.preimage (rawXor_translate_cont _).measurable
  have l : S ⊆ D := by
    intro x hx
    have z : rawXor (Nat.testBit 0) x = x := by funext i; simp [rawXor]
    exact mem_iUnion.mpr ⟨0,show rawXor (Nat.testBit 0) x ∈ S by rwa [z]⟩
  have e (g : Tape) (hg : ∃ n, ∀ i ≥ n, g i = false) : rawXor g ⁻¹' D = D := by
    have u (r : Tape) (a : rawXor g r ∈ D) : r ∈ D := by
      obtain ⟨n,b⟩ := mem_iUnion.mp a
      obtain ⟨k,hk⟩ := hg
      obtain ⟨m,hm⟩ := encode (x:=rawXor n.testBit g) ⟨max n k,by
        intro i hi
        simp [rawXor,(Bool.eq_false_iff.mpr
          (show n.testBit i ≠ true from fun t => (bit_bound t).not_ge (by omega))),hk i (by omega)]⟩
      have z : rawXor m.testBit r = rawXor n.testBit (rawXor g r) := by
        rw [hm]
        funext i
        unfold rawXor
        cases n.testBit i <;> cases g i <;> cases r i <;> rfl
      exact mem_iUnion.mpr ⟨m,show rawXor m.testBit r ∈ S by rw [z]; exact b⟩
    exact Set.ext fun r => ⟨u r,fun a => u _ (by rwa [rawXor_add_cancel])⟩
  have t := (finite_flip_zero_one D d.nullMeasurableSet e).resolve_left
    (p.trans_le (measure_mono l)).ne'
  have a : ∀ᵐ r ∂fairHaar, r ∈ D := by
    rw [ae_iff]
    change fairHaar Dᶜ = 0
    rw [measure_compl d (measure_ne_top _ _),measure_univ,t,tsub_self]
  exact a.mono fun _ x => mem_iUnion.mp x

end
end RR.Slice

namespace RR.Slice
noncomputable section

def recovers (a : Cube.Point) (f : Tape → Tape) (E : Record) : Set Tape :=
  {r | Reduces (record a f r) (columns E (graph r)) ∧ Reduces E (record a f r)}

theorem recovery_ae {a : Cube.Point} {f : Tape → Tape} {E : Record}
    (m : Measurable f) (i : Invariant f)
    (p : 0 < fairHaar (recovers a f E)) : ∀ᵐ r ∂fairHaar, r ∈ recovers a f E := by
  have b : Observable (record a f) := graph_obs (lifted_measurable _ m)
  have c : Observable (fun _ => E) := fun _ => measurableSet_const _
  have u : MeasurableSet (recovers a f E) :=
    (reduction_obs b (columns_obs E)).inter (reduction_obs c b)
  have q := (Cube.fixed_name a).2
  have t : ∀ᵐ r ∂fairHaar, ∀ n : ℕ, Reduces (graph (Cube.name a (rawXor n.testBit r)))
      (columns (Cube.cuts a) (graph (rawXor n.testBit r))) := by
    apply ae_all_iff.mpr
    intro n
    have d : MeasurePreserving (rawXor n.testBit) fairHaar fairHaar :=
      ⟨(rawXor_translate_cont _).measurable,InvariantsUniversality.JPCube.fairHaar_translate _⟩
    have ae := d.quasiMeasurePreserving.ae q
    filter_upwards [ae] with r hr
    exact hr.1
  filter_upwards [q,t,saturation u p] with r h y z
  obtain ⟨n,z⟩ := z
  change Reduces (record a f (rawXor n.testBit r)) (columns E (graph (rawXor n.testBit r))) ∧ Reduces E (record a f (rawXor n.testBit r)) at z
  obtain ⟨g,j⟩ := z
  have e := actual_degree_finite_flip r n.testBit (short n)
  have v := (graph_iff _ _).mpr ((actualDegree_eq_iff _ _).mp e).1
  have l := (graph_iff _ _).mpr (lifted_le a i e (y n) h.1)
  have k := (graph_iff _ _).mpr (lifted_le a i e.symm h.1 (y n))
  exact ⟨l.trans (g.trans (col_pair (col_left _ _) (v.trans (col_right _ _)))),j.trans k⟩

/-- End of the fixed-parameter lemma, starting with recovery on a positive set. -/
theorem positive_to_slice {a : Cube.Point} {f : Tape → Tape} {E : Record}
    (m : Measurable f) (i : Invariant f)
    (raise : ∀ᵐ r ∂fairHaar, Strict (Cube.name a r) (f (Cube.name a r)))
    (p : 0 < fairHaar (recovers a f E)) :
    (Reduces (Cube.cuts a) E ∧ ¬ Reduces E (Cube.cuts a)) ∧
    ∀ᵐ r ∂fairHaar,
      Reduces (graph (f (Cube.name a r))) (columns E (graph r)) ∧
      Reduces (columns E (graph r)) (graph (f (Cube.name a r))) := by
  have q := recovery_ae m i p
  constructor
  · apply parameter_strict (f:=f)
    exact lt_of_lt_of_le (by simp : 0 < fairHaar univ)
      (measure_mono_ae ((raise.and q).mono fun r h _ => h))
  filter_upwards [q,raise] with r hr s
  obtain ⟨l,k⟩ := lift_exact a f r s.1
  exact ⟨k.trans hr.1,col_pair (hr.2.trans l)
    ((col_right _ _).trans ((Cube.reverse a r).trans ((graph_iff _ _).mpr s.1)))⟩

end
end RR.Slice
