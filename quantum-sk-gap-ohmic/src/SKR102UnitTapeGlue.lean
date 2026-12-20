module

public import DLRPrior
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set
open scoped BigOperators

namespace Marked.UnitGlue

/-- One initial spin and one path on each integer unit block.
No probability law or regularity beyond the exact original PathP
is assumed for the deterministic constructor. -/
abbrev Tape := Bool × (ℤ→PathP)

def parity (z : PathP) (u : ℝ) : ℕ := if bitP z 0 = bitP z u then 0 else 1

/-- Traversing all unit blocks between zero and k changes the sign by
their total parity, in either direction. -/
def count (q : Tape) (k : ℤ) : ℕ :=
  ∑ i ∈ Finset.Ico (min (0:ℤ) k) (max 0 k), parity (q.2 i) 1

def start (q : Tape) (k : ℤ) : Bool := nextBit (count q k) q.1

def segment (q : Tape) (k : ℤ) (u : ℝ) : Bool :=
  nextBit (parity (q.2 k) u) (start q k)

def gluedBit (q : Tape) (t : ℝ) : Bool :=
  segment q ⌊t⌋ (t-((⌊t⌋:ℤ):ℝ))

private theorem next_add (m n : ℕ) (s : Bool) :
    nextBit (m+n) s = nextBit n (nextBit m s) := by
  by_cases hm : Even m <;> by_cases hn : Even n <;>
    cases s <;> simp [nextBit,Nat.even_add,hm,hn]

private theorem next_twice (m : ℕ) (s : Bool) :
    nextBit m (nextBit m s) = s := by
  by_cases h : Even m <;> cases s <;> simp [nextBit,h]

private theorem next_not (m : ℕ) (s : Bool) :
    nextBit m (!s) = !(nextBit m s) := by
  by_cases h : Even m <;> cases s <;> simp [nextBit,h]

@[simp] theorem segment_zero (q : Tape) (k : ℤ) : segment q k 0=start q k := by
  simp [segment,parity,nextBit]

private theorem count_succ_of_nonneg (q : Tape) {k : ℤ} (hk : 0≤k) :
    count q (k+1) = count q k + parity (q.2 k) 1 := by
  have hk' : 0≤k+1 := by omega
  have E : Finset.Ico (0:ℤ) (k+1) = insert k (Finset.Ico 0 k) := by
    ext i
    simp only [Finset.mem_Ico,Finset.mem_insert]
    omega
  have hnot : k∉Finset.Ico (0:ℤ) k := by simp [Finset.mem_Ico]
  simp only [count,min_eq_left hk,max_eq_right hk,min_eq_left hk',max_eq_right hk']
  rw [E,Finset.sum_insert hnot,Nat.add_comm]

private theorem count_of_neg (q : Tape) {k : ℤ} (hk : k<0) :
    count q k = count q (k+1) + parity (q.2 k) 1 := by
  have hkn : k≤0 := hk.le
  have hk' : k+1≤0 := by omega
  have E : Finset.Ico k (0:ℤ) = insert k (Finset.Ico (k+1) 0) := by
    ext i
    simp only [Finset.mem_Ico,Finset.mem_insert]
    omega
  have hnot : k∉Finset.Ico (k+1) (0:ℤ) := by
    simp only [Finset.mem_Ico]
    omega
  simp only [count,min_eq_right hkn,max_eq_left hkn,min_eq_right hk',max_eq_left hk']
  rw [E,Finset.sum_insert hnot,Nat.add_comm]

/-- The right boundary of each segment is literally the next start,
also for negative blocks where the anchor is approached backwards. -/
theorem start_succ (q : Tape) (k : ℤ) : start q (k+1) = segment q k 1 := by
  change nextBit (count q (k+1)) q.1 =
    nextBit (parity (q.2 k) 1) (nextBit (count q k) q.1)
  by_cases hk : 0≤k
  · rw [count_succ_of_nonneg q hk,next_add]
  · rw [count_of_neg q (lt_of_not_ge hk),next_add]
    exact (next_twice _ _).symm

@[simp] theorem start_zero (q : Tape) : start q 0=q.1 := by
  simp [start,count,nextBit]

private theorem segment_meas_time (q : Tape) (k : ℤ) : Measurable (segment q k) := by
  have p : Measurable (parity (q.2 k)) :=
    measurable_const.ite (measurableSet_eq_fun measurable_const (bitPath (q.2 k))) measurable_const
  exact (show Measurable (fun n : ℕ=>nextBit n (start q k)) from Measurable.of_discrete).comp p

theorem gluedBit_meas_time (q : Tape) : Measurable (gluedBit q) := by
  let f : ℤ×ℝ→Bool := fun x=>segment q x.1 (x.2-(x.1:ℝ))
  have h : Measurable f :=
    measurable_from_prod_countable_right (fun k=>(segment_meas_time q k).comp
      (measurable_id.sub_const (k:ℝ)))
  exact h.comp ((Int.measurable_floor (R:=ℝ)).prodMk measurable_id)

private theorem parity_meas_path (u : ℝ) : Measurable (fun z : PathP=>parity z u) :=
  measurable_const.ite (measurableSet_eq_fun (bitMeas 0) (bitMeas u)) measurable_const

private theorem count_meas (k : ℤ) : Measurable (fun q : Tape=>count q k) := by
  unfold count
  apply Finset.measurable_sum
  intro i _
  exact (parity_meas_path 1).comp ((measurable_pi_apply i).comp measurable_snd)

private theorem next_meas : Measurable (fun xs : ℕ×Bool=>nextBit xs.1 xs.2) :=
  Measurable.of_discrete

theorem start_meas (k : ℤ) : Measurable (fun q : Tape=>start q k) :=
  next_meas.comp ((count_meas k).prodMk measurable_fst)

theorem gluedBit_meas_tape (t : ℝ) : Measurable (fun q : Tape=>gluedBit q t) := by
  let k : ℤ := ⌊t⌋
  let u : ℝ := t-(k:ℝ)
  have h : Measurable (fun q : Tape=>parity (q.2 k) u) :=
    (parity_meas_path u).comp ((measurable_pi_apply k).comp measurable_snd)
  exact next_meas.comp (h.prodMk (start_meas k))

private theorem segment_right (q : Tape) (k : ℤ) (u : ℝ) :
    ContinuousWithinAt (segment q k) (Ici u) u := by
  let f : Bool→Bool :=
    fun a=>nextBit (if bitP (q.2 k) 0 = a then 0 else 1) (start q k)
  have hf : Continuous f := continuous_of_discreteTopology
  exact hf.continuousAt.comp_continuousWithinAt ((q.2 k).property.2.2 u)

private theorem segment_continuousAt (q : Tape) (k : ℤ) (u : ℝ)
    (h : ContinuousAt (bitP (q.2 k)) u) : ContinuousAt (segment q k) u := by
  let f : Bool→Bool :=
    fun a=>nextBit (if bitP (q.2 k) 0 = a then 0 else 1) (start q k)
  have hf : Continuous f := continuous_of_discreteTopology
  exact hf.continuousAt.comp h

/-- Real-time local right continuity uses the right block at an integer,
not a reflected left-continuous representative. -/
theorem gluedBit_right (q : Tape) (t : ℝ) :
    ContinuousWithinAt (gluedBit q) (Ici t) t := by
  let k : ℤ := ⌊t⌋
  let f : ℝ→Bool := fun v=>segment q k (v-(k:ℝ))
  have hl : (k:ℝ)≤t := Int.floor_le t
  have hu : t<(k:ℝ)+1 := Int.lt_floor_add_one t
  have hF : ∀ᶠ v in 𝓝[Ici t] t, ⌊v⌋=k := by
    filter_upwards [self_mem_nhdsWithin (s:=Ici t) (a:=t),
      (eventually_lt_nhds hu).filter_mono nhdsWithin_le_nhds] with v hv hw
    exact Int.floor_eq_iff.mpr ⟨hl.trans hv,hw⟩
  have hS : Tendsto (fun v : ℝ=>v-(k:ℝ)) (𝓝[Ici t] t)
      (𝓝[Ici (t-(k:ℝ))] (t-(k:ℝ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin (s:=Ici t) (a:=t)] with v hv
    change t-(k:ℝ) ≤ v-(k:ℝ)
    exact sub_le_sub_right (show t ≤ v from hv) (k:ℝ)
  have h : Tendsto f (𝓝[Ici t] t) (𝓝 (gluedBit q t)) :=
    (segment_right q k (t-(k:ℝ))).tendsto.comp hS
  exact h.congr' (hF.mono fun v hv=>by simp only [f,gluedBit,hv])

/-- The only possible discontinuities lie at integers or are translates
of a discontinuity of an individual original unit path. -/
def breakTimes (q : Tape) : Set ℝ :=
  Set.range (fun k : ℤ=>(k:ℝ)) ∪
    ⋃ k : ℤ, (fun u : ℝ=>(k:ℝ)+u) '' {u | ¬ContinuousAt (bitP (q.2 k)) u}

theorem breakTimes_countable (q : Tape) : (breakTimes q).Countable :=
  (Set.countable_range _).union
    (Set.countable_iUnion fun k=>(q.2 k).property.2.1.image (fun u : ℝ=>(k:ℝ)+u))

theorem gluedBit_continuousAt (q : Tape) {t : ℝ} (h : t∉breakTimes q) :
    ContinuousAt (gluedBit q) t := by
  let k : ℤ := ⌊t⌋
  let f : ℝ→Bool := fun v=>segment q k (v-(k:ℝ))
  have hl : (k:ℝ)<t :=
    lt_of_le_of_ne (Int.floor_le t) (fun e=>h (Or.inl ⟨k,e⟩))
  have hu : t<(k:ℝ)+1 := Int.lt_floor_add_one t
  have hF : ∀ᶠ v in 𝓝 t, ⌊v⌋=k := by
    filter_upwards [eventually_gt_nhds hl,eventually_lt_nhds hu] with v hv hw
    exact Int.floor_eq_iff.mpr ⟨hv.le,hw⟩
  have hLoc : ContinuousAt (bitP (q.2 k)) (t-(k:ℝ)) := by
    by_contra H
    exact h (Or.inr (Set.mem_iUnion.mpr ⟨k,t-(k:ℝ),H,by ring⟩))
  have hshift : Tendsto (fun v : ℝ=>v-(k:ℝ)) (𝓝 t) (𝓝 (t-(k:ℝ))) :=
    (continuous_id.sub continuous_const).continuousAt.tendsto
  have hseg : Tendsto (segment q k) (𝓝 (t-(k:ℝ))) (𝓝 (segment q k (t-(k:ℝ)))) :=
    (segment_continuousAt q k (t-(k:ℝ)) hLoc).tendsto
  have hf : Tendsto f (𝓝 t) (𝓝 (gluedBit q t)) := hseg.comp hshift
  exact hf.congr' (hF.mono fun v hv=>by simp only [f,gluedBit,hv])

/-- An actual whole-line, right-continuous original Marked.PathP. -/
def path (q : Tape) : PathP :=
  ⟨gluedBit q,gluedBit_meas_time q,
    (breakTimes_countable q).mono (fun _ h=>by
      by_contra h'
      exact h (gluedBit_continuousAt q h')),
    gluedBit_right q⟩

theorem path_meas : Measurable path :=
  (Measurable.of_eval gluedBit_meas_tape).subtype_mk

theorem path_bit (q : Tape) (t : ℝ) : bitP (path q) t=gluedBit q t := rfl

theorem path_bit_Ico (q : Tape) (k : ℤ) {u : ℝ} (h : u∈Ico (0:ℝ) 1) :
    bitP (path q) ((k:ℝ)+u)=segment q k u := by
  have F : ⌊(k:ℝ)+u⌋=k := Int.floor_eq_iff.mpr
    ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [path_bit,gluedBit,F]
  congr 1
  ring

@[simp] theorem path_bit_int (q : Tape) (k : ℤ) :
    bitP (path q) (k:ℝ)=start q k := by
  simpa only [add_zero,segment_zero] using
    path_bit_Ico q k (u:=0) ⟨le_rfl,zero_lt_one⟩

@[simp] theorem path_bit_zero (q : Tape) : bitP (path q) 0=q.1 := by
  simpa only [Int.cast_zero,start_zero] using path_bit_int q 0

theorem path_bit_Icc (q : Tape) (k : ℤ) {u : ℝ} (h : u∈Icc (0:ℝ) 1) :
    bitP (path q) ((k:ℝ)+u)=segment q k u := by
  rcases lt_or_eq_of_le h.2 with hu|hu
  · exact path_bit_Ico q k ⟨h.1,hu⟩
  · subst u
    calc
      bitP (path q) ((k:ℝ)+1) = bitP (path q) ((k+1:ℤ):ℝ) := by
        rw [Int.cast_add,Int.cast_one]
      _ = start q (k+1) := path_bit_int q (k+1)
      _ = segment q k 1 := start_succ q k

/-- Fixed-false unit calendars give the literal XOR readout used in
the finite-cylinder product calculation. -/
theorem segment_xor_of_false (q : Tape) (k : ℤ) (u : ℝ)
    (h0 : bitP (q.2 k) 0 = false) :
    segment q k u = (start q k ^^ bitP (q.2 k) u) := by
  unfold segment parity
  rw [h0]
  cases (bitP (q.2 k) u) <;> cases (start q k) <;> simp [nextBit]

theorem path_bit_xor (q : Tape) (k : ℤ) {u : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (h0 : bitP (q.2 k) 0 = false) :
    bitP (path q) ((k:ℝ)+u) = (start q k ^^ bitP (q.2 k) u) :=
  (path_bit_Icc q k hu).trans (segment_xor_of_false q k u h0)

theorem start_succ_xor (q : Tape) (k : ℤ) (h0 : bitP (q.2 k) 0 = false) :
    start q (k+1) = (start q k ^^ bitP (q.2 k) 1) :=
  (start_succ q k).trans (segment_xor_of_false q k 1 h0)

theorem path_same_block_relative (q : Tape) (k : ℤ) {u v : ℝ}
    (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) :
    bitP (path q) ((k:ℝ)+v) =
      nextBit (if bitP (q.2 k) u = bitP (q.2 k) v then 0 else 1)
        (bitP (path q) ((k:ℝ)+u)) := by
  rw [path_bit_Icc q k hu,path_bit_Icc q k hv]
  cases b₀ : bitP (q.2 k) 0 <;> cases bu : bitP (q.2 k) u <;>
    cases bv : bitP (q.2 k) v <;> cases bs : start q k <;>
    simp [segment,parity,b₀,bu,bv,bs,nextBit]

theorem path_bit_not_initial (s : Bool) (z : ℤ→PathP) (t : ℝ) :
    bitP (path (!s,z)) t = !(bitP (path (s,z)) t) := by
  change nextBit (parity (z ⌊t⌋) (t-((⌊t⌋:ℤ):ℝ))) (nextBit (count (s,z) ⌊t⌋) (!s)) =
    !(nextBit (parity (z ⌊t⌋) (t-((⌊t⌋:ℤ):ℝ))) (nextBit (count (s,z) ⌊t⌋) s))
  rw [next_not,next_not]

#print axioms path_meas
#print axioms path_bit_Icc
#print axioms path_bit_xor
#print axioms path_same_block_relative
#print axioms path_bit_not_initial

end Marked.UnitGlue
