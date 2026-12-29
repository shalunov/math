import RR.Atoms
import RR.Completeness
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology symmDiff
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteHead
open RR.Enum RR.Transport
namespace RR.Slice
noncomputable section

theorem prefix_test {n : ℕ} {C : Set Tape} (h : PrefixDetermined n C) :
    ∃ P, Test P ∧ ∀ E r k, P (columns E (graph r)) k ↔ r ∈ C := by
  let s := (Finset.range (2^n)).filter (fun i => i.testBit ∈ C)
  let P := fun X (_ : ℕ) => ∃ m ∈ s, Cube.bits X m n
  refine ⟨P,?_,fun E r k => ?_⟩
  · apply test_exists_fin
    intro m
    unfold Cube.bits
    apply test_all (fun _ => .const n)
    exact test_mem fun _ => .pair (.const 1) (.pair .right (digit_r (.const _) .right))
  constructor
  · rintro ⟨m,u,g⟩
    have e : ∀ i < n, m.testBit i = r i := fun i hi =>
      Prediction.same_bit ((graph_pair _ _ _).mp ((col_one _ _ _).mp (g i hi)))
    exact (h _ _ e).mp (Finset.mem_filter.mp u).2
  intro hr
  obtain ⟨m,hm,e⟩ := bit_cover r n
  exact ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm,(h _ _ e).mpr hr⟩,
    fun i hi => (col_one _ _ _).mpr ((graph_pair _ _ _).mpr (congrArg _ (e i hi)))⟩

def success (A E : Record) (F : Record → Record) := {r | F (columns E (graph r)) = A}

theorem success_meas (A E : Record) {F : Record → Record} (u : Operator F) :
    MeasurableSet (success A E F) := by
  let P := fun X k => k ∈ F X
  let Q (i : ℕ) := if i ∈ A then Mass.event P E i else (Mass.event P E i)ᶜ
  have f : success A E F = ⋂ i, Q i := by
    ext r
    rw [mem_iInter]
    constructor
    · intro e i
      change F (columns E (graph r)) = A at e
      by_cases v : i ∈ A <;> simp [Q,v,Mass.event,P,e]
    intro g
    apply Set.ext
    intro i
    have t := g i
    by_cases v : i ∈ A <;> simp [Q,v,Mass.event,P] at t ⊢ <;> exact t
  rw [f]
  apply MeasurableSet.iInter
  intro i
  have m := Mass.event_meas (P:=P) u E i
  unfold Q
  split
  · exact m
  exact m.compl

theorem fixed_cancel {A E : Record} {F : Record → Record} (u : Operator F)
    (g : 0 < fairHaar (success A E F)) : Reduces A E := by
  let S := success A E F
  have p : 0 < fairHaar.real S := ENNReal.toReal_pos g.ne' (measure_ne_top _ _)
  obtain ⟨n,C,h,err⟩ := finite_read_approximates_borel_event (success_meas A E u)
    (show 0 < fairHaar.real S/3 by positivity)
  have a : fairHaar.real (S ∆ C) < fairHaar.real S/3 := by
    have t := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr err
    rwa [ENNReal.toReal_ofReal (by positivity)] at t
  obtain ⟨b,d,lo,hi⟩ := Cube.rational_between
    (measureReal_nonneg (μ:=fairHaar) (s:=S ∆ C))
    (show fairHaar.real (S ∆ C) < fairHaar.real S - fairHaar.real (S ∆ C) by linarith)
  obtain ⟨T,t,v⟩ := prefix_test h
  let P := fun X k => T X k ∧ k ∈ F X
  have q : Test P := t.and u
  have r := Mass.threshold_test q (a:=fun _ => d) (b:=fun _ => b)
    (fun _ => .const d) (fun _ => .const b)
  refine ⟨_,r,?_⟩
  ext i
  change (d : ℝ) < b * fairHaar.real (Mass.event P E i) ↔ _
  have e : Mass.event P E i = {z | z ∈ C ∧ i ∈ F (columns E (graph z))} := by
    ext z
    exact and_congr (v E z i) Iff.rfl
  rw [e]
  constructor
  · intro l
    by_contra k
    have sub : {z | z ∈ C ∧ i ∈ F (columns E (graph z))} ⊆ S ∆ C := by
      rintro z ⟨x,w⟩
      refine Or.inr ⟨x,fun f => k ?_⟩
      exact (show F (columns E (graph z)) = A from f) ▸ w
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (measureReal_mono sub)
      (Nat.cast_nonneg b))) (lo.trans l)
  intro k
  have sub : S ⊆ {z | z ∈ C ∧ i ∈ F (columns E (graph z))} ∪ (S ∆ C) := by
    intro z hz
    by_cases x : z ∈ C
    · exact Or.inl ⟨x,(show F (columns E (graph z)) = A from hz).symm ▸ k⟩
    exact .inr (.inl ⟨hz,x⟩)
  exact hi.trans_le (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr
    ((measureReal_mono sub).trans (measureReal_union_le _ _))) (Nat.cast_nonneg b))

/-- Every operator is coded by an index at one fixed computable tape. -/
def decode (e : ℕ) (X : Record) : Record :=
  {k | ∃ d, W e (fun _ => false) (Nat.pair d k) = true ∧ mask d ⊆ X}

theorem numbered {F : Record → Record} (u : Operator F) : ∃ e, F = decode e := by
  obtain ⟨T,t,h⟩ := (listed_iff F).mpr u
  let w := fun k => decide (T k)
  let x : Tape := fun _ => false
  have d : Semi (tapeOracle x) (fun k => w k = true) := by
    simpa [w] using t (tapeOracle x)
  obtain ⟨e,q⟩ := (Prediction.semi_iff x w).mp d
  refine ⟨e,?_⟩
  funext X
  ext k
  change _ ↔ ∃ d, W e x (Nat.pair d k) = true ∧ mask d ⊆ X
  rw [q,h]
  simp [w]

theorem cancel {A E : Record}
    (p : 0 < fairHaar {r | Reduces A (columns E (graph r))}) : Reduces A E := by
  by_contra n
  let S (e : ℕ) := if Operator (decode e) then success A E (decode e) else ∅
  have t (e : ℕ) : fairHaar (S e) = 0 := by
    unfold S
    split
    · rename_i d
      exact nonpos_iff_eq_zero.mp (le_of_not_gt fun h => n (fixed_cancel d h))
    exact measure_empty
  have sub : {r | Reduces A (columns E (graph r))} ⊆ ⋃ e, S e := by
    rintro r ⟨F,u,h⟩
    obtain ⟨e,rfl⟩ := numbered u
    exact mem_iUnion.mpr ⟨e,by unfold S; rw [ite_eq_left u]; exact h⟩
  exact p.ne' (measure_mono_null sub (measure_iUnion_null t))

end
end RR.Slice

namespace RR.Slice
open InvariantsUniversality.Chapter8.YuRawCone8114
noncomputable section

theorem parameter_strict {a : Cube.Point} {f : Tape → Tape} {E : Record}
    (p : 0 < fairHaar {r | Strict (Cube.name a r) (f (Cube.name a r)) ∧
      Reduces (record a f r) (columns E (graph r)) ∧ Reduces E (record a f r)}) :
    Reduces (Cube.cuts a) E ∧ ¬ Reduces E (Cube.cuts a) := by
  constructor
  · apply cancel
    apply lt_of_lt_of_le p
    apply measure_mono
    rintro r ⟨h,l,_⟩
    have t : ActualTuringLe (Cube.name a r) (lifted a f r) :=
      ActualTuringLe.trans h.1 (join_projects _ _).1
    exact (col_left _ _).trans ((Cube.reverse a r).trans (((graph_iff _ _).mpr t).trans l))
  intro b
  obtain ⟨r,h,l,_⟩ := nonempty_of_measure_ne_zero p.ne'
  have t : Reduces (columns E (graph r)) (graph (Cube.name a r)) :=
    (col_pair (b.trans (col_left _ _)) (col_right _ _)).trans (Cube.reverse a r)
  exact h.2 (ActualTuringLe.trans (join_projects _ _).1 ((graph_iff _ _).mp (l.trans t)))

theorem lift_exact (a : Cube.Point) (f : Tape → Tape) (r : Tape)
    (p : ActualTuringLe (Cube.name a r) (f (Cube.name a r))) :
    Reduces (record a f r) (graph (f (Cube.name a r))) ∧
    Reduces (graph (f (Cube.name a r))) (record a f r) := by
  have t := (graph_iff r _).mp ((col_right _ _).trans (Cube.reverse a r))
  exact ⟨(graph_iff _ _).mpr (join_upper (ActualTuringLe.refl _) (ActualTuringLe.trans t p)),
    (graph_iff _ _).mpr (join_projects _ _).1⟩

end
end RR.Slice
