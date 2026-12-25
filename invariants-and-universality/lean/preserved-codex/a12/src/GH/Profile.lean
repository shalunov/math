import GH.Projection
import GH.MeasNormal
import GH.Chain
import GH.MeasColor

namespace GH
universe u
variable {X : Type u} {G : SimpleGraph X} {K : Exhaust G}

theorem quant [MeasurableSpace X] [StandardBorelSpace X] (h : Borels G K) : Quant G := by
  intro Y _ _ v hv P hp
  have b (i) := finite_proj (fun y w => K.rel i (v y) w ∧ P y w)
    (((h.rel i).preimage ((hv.comp measurable_fst).prodMk measurable_snd)).inter hp)
    (fun y => (K.fin i _).subset fun _ e => e.1)
  refine (MeasurableSet.iUnion b).congr (Set.ext fun y => ?_)
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, K.reach, ← exists_and_right]
  exact exists_comm

def D (f : X → Par) (x : Par) := {v | {n | f v n ≤ x n}.Infinite}

theorem meas_D [MeasurableSpace X] {f : X → Par} (h : Measurable f) : Joint (D f) := by
  have m (n : ℕ) : MeasurableSet {p : Par × X | f p.2 n ≤ p.1 n} :=
    measurableSet_le (h.comp measurable_snd).eval measurable_fst.eval
  refine (MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n =>
    (m n).inter (MeasurableSet.const (k < n))).congr (Set.ext fun p => ?_)
  simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨Set.infinite_of_forall_exists_gt, fun e => e.exists_gt⟩

variable (G) [G.LocallyFinite] (K) (r : ℕ)
def Z (p : Bool) (x : Par) := {v | ∃ j : ℕ, j%2 = p.toNat ∧ v ∈ V G K r x j}
def T (p : Bool) (x : Par) (j : ℕ) :=
  if j%2 = p.toNat then U G (A r x) (W G K r x) j else ∅

open Classical in
noncomputable def shade (p : Bool) (s : Par × X) : Bool :=
  if Split G r (Z G K r p s.1) (T G K r p s.1) s.2 then true else false

open Classical in
noncomputable def color (s : Par × X) : Bool × Bool :=
  if s.2 ∈ Z G K r false s.1 then (false, shade G K r false s) else (true, shade G K r true s)

theorem color_fin (x : Par) (c : Bool × Bool) (v : X) :
    {w | F G r {z | z ∈ D (a G K) x ∧ color G K r (x,z) = c} v w}.Finite := by
  obtain ⟨p,b⟩ := c
  obtain ⟨bd,sep⟩ := enlargement (A_sum r x) (W_bound G K r x)
  have sb : Sep G r (T G K r p x) := by
    intro i j lt z hz
    unfold T at *
    split at hz
    next hi =>
      split
      next hj => exact sep i j lt (hi.trans hj.symm) z hz
      exact .inr fun _ _ e => e
    exact hz.elim
  have cov (z) (h : z ∈ Z G K r p x) : ∃ i, Inside G r (Z G K r p x) (T G K r p x) z i := by
    obtain ⟨i,hi,hz⟩ := h
    refine ⟨i, fun w _ d => ?_⟩
    rw [T, ite_eq_left hi]
    exact subset_U _ _ _ _ ⟨z,hz,near_symm d⟩
  have bounds (i) : ∃ m, Bound G (4*r) (T G K r p x i) m := by
    unfold T
    split
    · exact bd i
    · exact ⟨0,fun _ _ h => h.left.elim⟩
  apply (colors_fin G r _ _ sb cov bounds (b = true) v).subset
  intro w f
  refine F.mono f ?_ le_rfl
  rintro z ⟨hz,e⟩
  have both : z ∈ Z G K r false x ∨ z ∈ Z G K r true x := by
    obtain ⟨n,hn,l⟩ := hz.exists_gt (26*r)
    obtain ⟨j,jl,ju⟩ := block r x l.le
    have hj : z ∈ V G K r x j := ⟨n,jl,ju,hn⟩
    rcases show j%2 = 0 ∨ j%2 = 1 by omega with h | h
    · exact .inl ⟨j,h,hj⟩
    · exact .inr ⟨j,h,hj⟩
  simp only [color] at e
  split at e <;> cases e
  · exact ⟨by assumption, by simp [shade]⟩
  · exact ⟨both.resolve_left (by assumption), by simp [shade]⟩

variable [MeasurableSpace X] [StandardBorelSpace X]
theorem meas_color (h : Borels G K) : Measurable (color G K r) := by
  classical
  have q : Quant G := quant h
  have mv (i) : Joint (fun x => V G K r x i) := by
    unfold Joint V
    simp only [Set.mem_ofPred_eq]
    rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun n => ?_
    exact (measurableSet_le ((measurable_N r i).comp measurable_fst) measurable_const).inter
      ((measurableSet_lt measurable_const ((measurable_N r (i+1)).comp measurable_fst)).inter
        (measurableSet_le ((meas_a q h).comp measurable_snd).eval measurable_fst.eval))
  have mw (i) : Joint (fun x => W G K r x i) :=
    meas_thick q h.adj (measurable_const (a := r)) (mv i)
  have mz (p) : Joint (Z G K r p) := by
    unfold Joint Z
    simp only [Set.mem_ofPred_eq]
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter (mv i)
  have ms (p) : Measurable (shade G K r p) := by
    have mt (i) : Joint (fun x => T G K r p x i) := by
      unfold T
      by_cases e : i%2 = p.toNat
      · simp only [ite_eq_left e]
        exact meas_U q h.adj (A := A r) (W := W G K r) (measurable_A r) mw i
      · simp only [ite_eq_right e]
        exact MeasurableSet.empty
    exact Measurable.ite (meas_split q h.adj (mz p) (U := T G K r p) mt r)
      measurable_const measurable_const
  exact Measurable.ite (mz false) (measurable_const.prodMk (ms false))
    (measurable_const.prodMk (ms true))

theorem profile (h : Borels G K) :
    ∃ f : X → Par, Measurable f ∧ Joint (D f) ∧ ∀ s : ℕ, 1 ≤ s →
      ∃ c : Par × X → Bool × Bool, Measurable c ∧ ∀ x b v,
        {w | F G s {z | z ∈ D f x ∧ c (x,z) = b} v w}.Finite :=
  ⟨a G K, meas_a (quant h) h, meas_D (meas_a (quant h) h),
    fun s _ => ⟨color G K s, meas_color G K s h, color_fin G K s⟩⟩
end GH
