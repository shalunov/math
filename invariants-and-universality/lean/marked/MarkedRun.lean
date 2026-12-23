module

public import MarkedCompact

@[expose] public section

open Set Function Filter Topology TopologicalSpace
open scoped Topology
namespace InvariantsUniversality.MarkedCompact
open JPCube MarkedRoster

noncomputable def cellKey (a : Row) (i : ℕ) : Finset (Fin (i+2) → Bool) := by
  classical
  exact (rosterSet a i).image (fun x d => x d.val)

theorem cellKey_eq_tail {a b : Row} (hR : range a.val = range b.val) {N : ℕ}
    (he : ∀ j ≥ N, a.val j = b.val j) {i : ℕ} (hi : N ≤ i) :
    cellKey a i = cellKey b i := by
  simp [cellKey,rosterSet_eq_tail hR he hi]

theorem cellKey_locally_constant (a : Row) (i : ℕ) :
    ∀ᶠ b : Row in 𝓝 a, cellKey b i = cellKey a i := by
  classical
  let D : Set Row := {b | ∀ j ≤ i, b.val j ∈ PiNat.cylinder (a.val j) (i+2)}
  have ho : IsOpen D := by
    rw [show D = Subtype.val ⁻¹' (Iio (i+1)).pi (fun j => PiNat.cylinder (a.val j) (i+2)) by
      ext b
      simp [D,Set.mem_pi]]
    exact (isOpen_set_pi (finite_lt_nat _) (fun j _ => PiNat.isOpen_cylinder _ _ _)).preimage
      continuous_subtype_val
  have hDa : a ∈ D := fun _ _ => PiNat.mem_cylinder_iff.mpr fun _ _ => rfl
  filter_upwards [ho.mem_nhds hDa] with b hb
  apply Finset.ext
  intro c
  have he : ∀ j ≤ i, (fun d : Fin (i+2) => b.val j d.val) = (fun d : Fin (i+2) => a.val j d.val) :=
    fun j hj => funext (fun d => PiNat.mem_cylinder_iff.mp (hb j hj) d.val d.isLt)
  simp only [cellKey,rosterSet,Finset.image_image,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨j,hj,hjc⟩
    exact ⟨j,hj,(he j (Nat.le_of_lt_succ hj)).symm.trans hjc⟩
  · rintro ⟨j,hj,hjc⟩
    exact ⟨j,hj,(he j (Nat.le_of_lt_succ hj)).trans hjc⟩

namespace Schedule
@[simp] theorem gapCount_zero (s : Schedule) : s.gapCount 0 = 0 := by simp [gapCount,s.zero]

theorem gapIndex_pos (s : Schedule) (k : ℕ) : 0 < s.gapIndex k := by
  by_contra h
  have he : s.gapIndex k = 0 := by omega
  have hl := s.gapIndex_spec k
  rw [he,s.gapCount_zero] at hl
  omega

def blockNumber (s : Schedule) (k : ℕ) : ℕ := s.gapIndex k - 1
def width (s : Schedule) (i : ℕ) : ℕ := s.gapCount (i+1) - s.gapCount i

theorem blockNumber_succ (s : Schedule) (k : ℕ) : s.blockNumber k + 1 = s.gapIndex k := by
  have := s.gapIndex_pos k
  unfold blockNumber
  omega

theorem blockNumber_left (s : Schedule) (k : ℕ) : s.gapCount (s.blockNumber k) ≤ k := by
  apply s.gapIndex_prev
  have := s.blockNumber_succ k
  omega

theorem blockNumber_right (s : Schedule) (k : ℕ) : k < s.gapCount (s.blockNumber k + 1) := by
  rw [s.blockNumber_succ]
  exact s.gapIndex_spec k

theorem blockNumber_eq {s : Schedule} {i k : ℕ} (hl : s.gapCount i ≤ k)
    (hr : k < s.gapCount (i+1)) : s.blockNumber k = i := by
  have hsu := s.blockNumber_succ k
  have h1 := s.gapIndex_min hr
  have h2 : i < s.gapIndex k := by
    by_contra hh
    have hm := s.gapCount_mono.monotone (le_of_not_gt hh)
    have hk := s.gapIndex_spec k
    omega
  omega

def blockOffset (s : Schedule) (k : ℕ) : Fin (s.width (s.blockNumber k)) :=
  ⟨k-s.gapCount (s.blockNumber k),by
    have := s.blockNumber_left k
    have := s.blockNumber_right k
    unfold width
    omega⟩

theorem blockOffset_sum (s : Schedule) (k : ℕ) :
    s.gapCount (s.blockNumber k) + (s.blockOffset k).val = k := by
  have := s.blockNumber_left k
  change s.gapCount (s.blockNumber k) + (k-s.gapCount (s.blockNumber k)) = k
  omega

end Schedule

abbrev Policy (s : Schedule) :=
  (i : ℕ) → Finset (Fin (i+2) → Bool) → Equiv.Perm (Fin (s.width i))

noncomputable def reorder (s : Schedule) (P : Policy s) (a : Row) (k : ℕ) : ℕ :=
  let i := s.blockNumber k
  s.gapCount i + (P i (cellKey a i) (s.blockOffset k)).val

theorem reorder_in_block (s : Schedule) (P : Policy s) (a : Row) (k : ℕ) :
    s.gapCount (s.blockNumber k) ≤ reorder s P a k ∧
      reorder s P a k < s.gapCount (s.blockNumber k + 1) := by
  let i := s.blockNumber k
  have hhi := (P i (cellKey a i) (s.blockOffset k)).isLt
  have hle := s.gapCount_mono.monotone (Nat.le_succ i)
  simp only [Schedule.width] at hhi
  change s.gapCount i ≤ s.gapCount i + (P i (cellKey a i) (s.blockOffset k)).val ∧
    s.gapCount i + (P i (cellKey a i) (s.blockOffset k)).val < s.gapCount (i+1)
  omega

theorem reorder_blockNumber (s : Schedule) (P : Policy s) (a : Row) (k : ℕ) :
    s.blockNumber (reorder s P a k) = s.blockNumber k :=
  Schedule.blockNumber_eq (reorder_in_block s P a k).1 (reorder_in_block s P a k).2

theorem reorder_sameBlock {s : Schedule} {P : Policy s} {a b : Row} {k : ℕ}
    (h : cellKey a (s.blockNumber k) = cellKey b (s.blockNumber k)) :
    reorder s P a k = reorder s P b k := by
  simp [reorder,h]

theorem reorder_inverse (s : Schedule) (P : Policy s) (a : Row) :
    LeftInverse (reorder s (fun i A => (P i A).symm) a) (reorder s P a) := by
  intro k
  let i := s.blockNumber k
  let j := reorder s P a k
  have he : s.blockNumber j = i := reorder_blockNumber s P a k
  have hq : (s.blockOffset j).val = (P i (cellKey a i) (s.blockOffset k)).val := by
    change j-s.gapCount (s.blockNumber j) = _
    rw [he]
    simp [j,reorder,i]
  -- Transport dependent offsets along equality of block numbers
  -- before invoking the literal within-block permutation inverse.
  have hb (l : ℕ) (h : s.blockNumber j = l) :
      reorder s (fun i A => (P i A).symm) a j =
        s.gapCount l + ((P l (cellKey a l)).symm
          ⟨j - s.gapCount l, by
            subst l
            exact (s.blockOffset j).isLt⟩).val := by
    subst l
    rfl
  rw [hb i he]
  have he' : (⟨j-s.gapCount i,by
      rw [← he]
      exact (s.blockOffset j).isLt⟩ : Fin (s.width i)) = P i (cellKey a i) (s.blockOffset k) := Fin.ext (by
        change j-s.gapCount i = _
        rw [← hq]
        change j-s.gapCount i = j-s.gapCount (s.blockNumber j)
        rw [he])
  rw [he',Equiv.symm_apply_apply]
  exact s.blockOffset_sum k

theorem reorder_bijective (s : Schedule) (P : Policy s) (a : Row) :
    Bijective (reorder s P a) := by
  exact ⟨(reorder_inverse s P a).injective, (reorder_inverse s (fun i A => (P i A).symm) a).surjective⟩

noncomputable def compiledWord (s : Schedule) (P : Policy s) (a : Row) (j : ℕ) : Cantor ⊕ ℕ :=
  (s.address j).map a.val (reorder s P a)

theorem compiledWord_injective (s : Schedule) (P : Policy s) (a : Row) :
    Injective (compiledWord s P a) :=
  (Sum.map_injective.mpr ⟨a.property,(reorder_bijective s P a).1⟩).comp s.addressEquiv.injective

theorem compiledWord_range (s : Schedule) (P : Policy s) (a : Row) :
    range (compiledWord s P a) = {z | ∀ x, z = Sum.inl x → x ∈ range a.val} := by
  ext z
  cases z with
  | inl x =>
    constructor
    · rintro ⟨j,hj⟩ z hz
      have hz' := Sum.inl.inj hz
      subst z
      cases he : s.address j with
      | inl k => exact ⟨k,by simpa [compiledWord,he] using hj⟩
      | inr k => simp [compiledWord,he] at hj
    · intro hx
      obtain ⟨k,hk⟩ := hx x rfl
      exact ⟨s.slot k,by simpa [compiledWord] using hk⟩
  | inr k =>
    refine iff_of_true ?_ (by simp)
    obtain ⟨u,hu⟩ := (reorder_bijective s P a).2 k
    exact ⟨s.position (Sum.inr u),by rw [compiledWord,s.address_rightInverse (Sum.inr u)]; exact congrArg Sum.inr hu⟩

theorem compiledWord_exact (s : Schedule) (P : Policy s) (a b : Row) :
    (range (compiledWord s P a) = range (compiledWord s P b) ∧
      eventuallyEqual (compiledWord s P a) (compiledWord s P b)) ↔ R a b := by
  rw [compiledWord_range,compiledWord_range]
  change (_ ∧ _) ↔ (range a.val = range b.val ∧ eventuallyEqual a.val b.val)
  have hRange : {z : Cantor ⊕ ℕ | ∀ x, z = Sum.inl x → x ∈ range a.val} =
      {z : Cantor ⊕ ℕ | ∀ x, z = Sum.inl x → x ∈ range b.val} ↔ range a.val = range b.val := by
    constructor
    · intro h
      ext x
      simpa using (Set.ext_iff.mp h (Sum.inl x))
    · rintro h
      rw [h]
  rw [hRange]
  refine and_congr_right fun hr => ?_
  constructor
  · rintro ⟨N,h⟩
    refine ⟨N,fun j hj => ?_⟩
    have H := h (s.slot j) (hj.trans (s.self_le j))
    simpa [compiledWord] using H
  · rintro ⟨N,h⟩
    refine ⟨s.slot N, fun j hj => ?_⟩
    cases he : s.address j with
    | inl k =>
      have hpos : s.slot k = j := by simpa [he,Schedule.position] using s.position_rightInverse j
      have hk : N ≤ k := s.mono.le_iff_le.mp (hpos.symm ▸ hj)
      simp [compiledWord,he,h k hk]
    | inr k =>
      have hpos : k+s.gapIndex k = j := by simpa [he,Schedule.position] using s.position_rightInverse j
      have hi : j < s.slot (s.gapIndex k) := by
        have hg := s.gapIndex_spec k
        unfold Schedule.gapCount at hg
        omega
      have hk : N ≤ s.blockNumber k := by
        by_contra hneg
        have hs := s.blockNumber_succ k
        have hh : s.gapIndex k ≤ N := by omega
        exact (Nat.not_lt_of_le ((s.mono.monotone hh).trans hj)) hi
      simp [compiledWord,he,reorder_sameBlock (P := P) (cellKey_eq_tail hr h hk)]

noncomputable def markedAssembly (s : Schedule) (P : Policy s)
    (label : Cantor ⊕ ℕ → Cantor) (hlabel : Injective label) (a : Row) : Row :=
  ⟨label ∘ compiledWord s P a,hlabel.comp (compiledWord_injective s P a)⟩

theorem markedAssembly_relation (s : Schedule) (P : Policy s)
    {label : Cantor ⊕ ℕ → Cantor} (hlabel : Injective label) (a b : Row) :
    R (markedAssembly s P label hlabel a) (markedAssembly s P label hlabel b) ↔ R a b := by
  change (range (label ∘ compiledWord s P a) = range (label ∘ compiledWord s P b) ∧
    eventuallyEqual (label ∘ compiledWord s P a) (label ∘ compiledWord s P b)) ↔ R a b
  rw [range_comp,range_comp,hlabel.image_injective.eq_iff]
  have he : eventuallyEqual (label ∘ compiledWord s P a) (label ∘ compiledWord s P b) ↔
    eventuallyEqual (compiledWord s P a) (compiledWord s P b) := by
    unfold eventuallyEqual
    simp only [Function.comp_apply,hlabel.eq_iff]
  rw [he,compiledWord_exact]

theorem markedAssembly_head (s : Schedule) (P : Policy s)
    {label : Cantor ⊕ ℕ → Cantor} (hlabel : Injective label) (a b : Row) :
    (markedAssembly s P label hlabel a).val 0 = (markedAssembly s P label hlabel b).val 0 ↔
      a.val 0 = b.val 0 := by
  have h0 : s.address 0 = Sum.inl 0 := by simpa [s.zero] using s.address_data 0
  simp [markedAssembly,Function.comp_def,compiledWord,h0,hlabel.eq_iff]

theorem continuous_markedAssembly (s : Schedule) (P : Policy s)
    {label : Cantor ⊕ ℕ → Cantor} (hlabel : Injective label)
    (hc : Continuous (fun x => label (Sum.inl x))) :
    Continuous (markedAssembly s P label hlabel) := by
  refine (continuous_pi fun j => ?_).subtype_mk _
  cases hJ : s.address j with
  | inl i =>
    simpa [Function.comp_def,compiledWord,hJ] using
      hc.comp ((continuous_apply i).comp (continuous_subtype_val (p := fun a : ℕ → Cantor => Injective a)))
  | inr k =>
    refine continuous_iff_continuousAt.mpr fun a => ?_
    have hconst : ContinuousAt (fun _ : Row => label (Sum.inr (reorder s P a k))) a :=
      continuousAt_const
    apply hconst.congr
    filter_upwards [cellKey_locally_constant a (s.blockNumber k)] with b hb
    simp [compiledWord,hJ,reorder_sameBlock (P := P) hb]

abbrev Cell (n : ℕ) := Fin (n+2) → Bool
abbrev Key (n : ℕ) := Finset (Cell n)
abbrev Symbols (n p q : ℕ) := Cell n ⊕ Fin (p+q)

abbrev RunState (n : ℕ) :=
  Σ p q L : ℕ, (Symbols n p q → (Fin L → Bool)) × (Key n → Equiv.Perm (Fin q))

instance (n : ℕ) : TopologicalSpace (RunState n) := ⊥
instance (n : ℕ) : DiscreteTopology (RunState n) := discreteTopology_bot _
instance (n : ℕ) : Countable (RunState n) := by
  unfold RunState
  infer_instance

namespace RunState
def past {n : ℕ} (r : RunState n) : ℕ := r.1
def width {n : ℕ} (r : RunState n) : ℕ := r.2.1
def size {n : ℕ} (r : RunState n) : ℕ := r.past+r.width
def len {n : ℕ} (r : RunState n) : ℕ := r.2.2.1
def stems {n : ℕ} (r : RunState n) : Cell n ⊕ Fin r.size → Fin r.len → Bool := r.2.2.2.1
def policy {n : ℕ} (r : RunState n) : Key n → Equiv.Perm (Fin r.width) := r.2.2.2.2

def readLeft {n : ℕ} (r : RunState n) (u : Cell n) (k : ℕ) : Bool :=
  if hk : k < r.len then r.stems (Sum.inl u) ⟨k,hk⟩ else false

def readRight {n : ℕ} (r : RunState n) (j k : ℕ) : Bool :=
  if hj : j < r.size then
    if hk : k < r.len then r.stems (Sum.inr ⟨j,hj⟩) ⟨k,hk⟩ else false
  else false

def cell (n : ℕ) (a : Cantor) : Cell n := fun i => a i.val

def cellParent {n : ℕ} (u : Cell (n+1)) : Cell n := fun i => u (Fin.castLE (by omega) i)

def Sound {n : ℕ} (r : RunState n) : Prop :=
  0 < r.width ∧ n < r.len ∧ Injective r.stems

def Next {n : ℕ} (r : RunState n) (t : RunState (n+1)) : Prop :=
    t.past = r.size ∧ ∃ hL : r.len ≤ t.len, ∃ hp : r.size ≤ t.size,
      (∀ (u : Cell (n+1)) (k : Fin r.len),
        t.stems (Sum.inl u) (Fin.castLE hL k) = r.stems (Sum.inl (cellParent u)) k) ∧
      (∀ (u : Fin r.size) (k : Fin r.len),
        t.stems (Sum.inr (Fin.castLE hp u)) (Fin.castLE hL k) = r.stems (Sum.inr u) k)
end RunState

def runValid : Set ((n : ℕ) → RunState n) := {r |
  (r 0).past = 0 ∧ (∀ n, (r n).Sound) ∧ ∀ n, (r n).Next (r (n+1))}

theorem closed_runValid : IsClosed runValid := by
  rw [show runValid = ((fun r : (n : ℕ) → RunState n => r 0) ⁻¹' {z | z.past = 0}) ∩
    (⋂ n, (fun r : (n : ℕ) → RunState n => r n) ⁻¹' {z | z.Sound}) ∩
    (⋂ n, (fun r : (n : ℕ) → RunState n => (r n,r (n+1))) ⁻¹' {z | z.1.Next z.2}) by
      ext r
      simp [runValid,and_assoc]]
  have ce (n : ℕ) : Continuous (fun r : (i : ℕ) → RunState i => r n) := continuous_apply n
  exact (((isClosed_discrete _).preimage (ce 0)).inter (isClosed_iInter fun n =>
    (isClosed_discrete _).preimage (ce n))).inter (isClosed_iInter fun n =>
      (isClosed_discrete _).preimage ((ce n).prodMk (ce (n+1))))

abbrev Run := runValid

instance : PolishSpace Run := by
  let _ : PolishSpace ((n : ℕ) → RunState n) := PolishSpace.mk
  exact closed_runValid.polishSpace

namespace Run

theorem next_past (r : Run) (n : ℕ) : (r.val (n+1)).past = (r.val n).size :=
  (r.property.2.2 n).1

theorem len_le_succ (r : Run) (n : ℕ) : (r.val n).len ≤ (r.val (n+1)).len :=
  (r.property.2.2 n).2.choose

theorem size_le_succ (r : Run) (n : ℕ) : (r.val n).size ≤ (r.val (n+1)).size :=
  (r.property.2.2 n).2.choose_spec.choose

theorem len_mono (r : Run) : Monotone fun n => (r.val n).len := monotone_nat_of_le_succ (len_le_succ r)
theorem size_mono (r : Run) : Monotone fun n => (r.val n).size := monotone_nat_of_le_succ (size_le_succ r)

theorem past_mono (r : Run) : StrictMono fun n => (r.val n).past := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [next_past]
  have hpos := (r.property.2.1 n).1
  unfold RunState.size
  omega

theorem index_lt_len (r : Run) (n : ℕ) : n < (r.val n).len :=
  (r.property.2.1 n).2.1

theorem index_lt_size (r : Run) (n : ℕ) : n < (r.val n).size := by
  rw [← next_past]
  exact (Nat.lt_succ_self n).trans_le ((past_mono r).id_le (n+1))

theorem subst_left_succ (r : Run) (a : Cantor) (n k : ℕ) (hk : k < (r.val n).len) :
    (r.val (n+1)).stems (Sum.inl (RunState.cell (n+1) a)) ⟨k,hk.trans_le (len_le_succ r n)⟩ =
    (r.val n).stems (Sum.inl (RunState.cell n a)) ⟨k,hk⟩ :=
  (r.property.2.2 n).2.choose_spec.choose_spec.1 _ ⟨k,hk⟩

theorem subst_right_succ (r : Run) (n j k : ℕ) (hj : j < (r.val n).size)
    (hk : k < (r.val n).len) :
    (r.val (n+1)).stems (Sum.inr ⟨j,hj.trans_le (size_le_succ r n)⟩) ⟨k,hk.trans_le (len_le_succ r n)⟩ =
    (r.val n).stems (Sum.inr ⟨j,hj⟩) ⟨k,hk⟩ :=
  (r.property.2.2 n).2.choose_spec.choose_spec.2 ⟨j,hj⟩ ⟨k,hk⟩

theorem subst_left_later (r : Run) (a : Cantor) {n m k : ℕ} (h : n ≤ m)
    (hk : k < (r.val n).len) :
    (r.val m).stems (Sum.inl (RunState.cell m a)) ⟨k,hk.trans_le (len_mono r h)⟩ =
    (r.val n).stems (Sum.inl (RunState.cell n a)) ⟨k,hk⟩ := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact (subst_left_succ r a m k (hk.trans_le (len_mono r hm))).trans ih

theorem subst_right_later (r : Run) {n m j k : ℕ} (h : n ≤ m) (hj : j < (r.val n).size)
    (hk : k < (r.val n).len) :
    (r.val m).stems (Sum.inr ⟨j,hj.trans_le (size_mono r h)⟩) ⟨k,hk.trans_le (len_mono r h)⟩ =
    (r.val n).stems (Sum.inr ⟨j,hj⟩) ⟨k,hk⟩ := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact (subst_right_succ r m j k (hj.trans_le (size_mono r hm))
    (hk.trans_le (len_mono r hm))).trans ih

def dictionary (r : Run) (a : Cantor) : Cantor :=
  fun k => (r.val k).stems (Sum.inl (RunState.cell k a)) ⟨k,index_lt_len r k⟩

def palette (r : Run) (j : ℕ) : Cantor :=
  fun k => let n := max j k
    (r.val n).stems (Sum.inr ⟨j,(le_max_left j k).trans_lt (index_lt_size r n)⟩)
      ⟨k,(le_max_right j k).trans_lt (index_lt_len r n)⟩

theorem dictionary_matches (r : Run) (a : Cantor) (n : ℕ) (k : Fin (r.val n).len) :
    dictionary r a k.val = (r.val n).stems (Sum.inl (RunState.cell n a)) k := by
  by_cases hn : n ≤ k.val
  · exact subst_left_later r a hn k.isLt
  · exact (subst_left_later r a (le_of_not_ge hn) (index_lt_len r k.val)).symm

theorem palette_matches (r : Run) (n : ℕ) (j : Fin (r.val n).size) (k : Fin (r.val n).len) :
    palette r j.val k.val = (r.val n).stems (Sum.inr j) k := by
  let m := max j.val k.val
  by_cases hn : n ≤ m
  · exact subst_right_later r hn j.isLt k.isLt
  · exact (subst_right_later r (le_of_not_ge hn) ((le_max_left _ _).trans_lt (index_lt_size r m))
      ((le_max_right _ _).trans_lt (index_lt_len r m))).symm

def labels (r : Run) : Cantor ⊕ ℕ → Cantor :=
  Sum.elim (dictionary r) (palette r)

theorem label_injective (r : Run) : Injective (labels r) := by
  intro z z' h
  have hs (n) : Injective (r.val n).stems := (r.property.2.1 n).2.2
  cases z with
  | inl a =>
    cases z' with
    | inl b =>
      congr
      funext k
      have he : RunState.cell k a = RunState.cell k b :=
        Sum.inl.inj (hs k (funext fun k' => by
          rw [← dictionary_matches r a, ← dictionary_matches r b]
          exact congrFun h k'.val))
      exact congrFun he ⟨k,by omega⟩
    | inr j =>
      have h' : (Sum.inl (RunState.cell j a) : Cell j ⊕ Fin (r.val j).size) =
          Sum.inr ⟨j,index_lt_size r j⟩ :=
        hs j (funext fun k => by
          rw [← dictionary_matches r a,← palette_matches r]
          exact congrFun h k.val)
      cases h'
  | inr i =>
    cases z' with
    | inl a =>
      have h' : (Sum.inr ⟨i,index_lt_size r i⟩ : Cell i ⊕ Fin (r.val i).size) =
          Sum.inl (RunState.cell i a) :=
        hs i (funext fun k => by
          rw [← palette_matches r,← dictionary_matches r a]
          exact congrFun h k.val)
      cases h'
    | inr j =>
      let n := max i j
      have h' : (Sum.inr ⟨i,(le_max_left i j).trans_lt (index_lt_size r n)⟩ : Cell n ⊕ Fin (r.val n).size) =
          Sum.inr ⟨j,(le_max_right i j).trans_lt (index_lt_size r n)⟩ :=
        hs n (funext fun k => by
          rw [← palette_matches r,← palette_matches r]
          exact congrFun h k.val)
      exact congrArg Sum.inr (congrArg Fin.val (Sum.inr.inj h'))

theorem run_local (r : Run) (n : ℕ) :
    ∀ᶠ t : Run in 𝓝 r, t.val n = r.val n :=
  (((continuous_apply n).comp continuous_subtype_val).continuousAt (x := r))
    ((isOpen_discrete ({r.val n} : Set (RunState n))).mem_nhds (mem_singleton _))

theorem cell_local (a : Cantor) (n : ℕ) :
    ∀ᶠ b : Cantor in 𝓝 a, RunState.cell n b = RunState.cell n a := by
  filter_upwards [(PiNat.isOpen_cylinder _ a (n+2)).mem_nhds
    (PiNat.mem_cylinder_iff.mpr (fun _ _ => rfl))] with b hb
  exact funext fun j => PiNat.mem_cylinder_iff.mp hb j.val j.isLt

theorem continuous_dictionary : Continuous (fun q : Run × Cantor => dictionary q.1 q.2) := by
  refine continuous_pi fun n => continuous_iff_continuousAt.mpr fun q => ?_
  apply (continuousAt_const (y := dictionary q.1 q.2 n)).congr
  have ht := continuous_fst.continuousAt (x := q) (run_local q.1 n)
  have ha := continuous_snd.continuousAt (x := q) (cell_local q.2 n)
  filter_upwards [ht,ha] with p hT hA
  change p.1.val n = q.1.val n at hT
  change RunState.cell n p.2 = RunState.cell n q.2 at hA
  rw [show dictionary q.1 q.2 n = RunState.readLeft (q.1.val n) (RunState.cell n q.2) n by
    simp [dictionary,RunState.readLeft,index_lt_len],
    show dictionary p.1 p.2 n = RunState.readLeft (p.1.val n) (RunState.cell n p.2) n by
      simp [dictionary,RunState.readLeft,index_lt_len],hT,hA]

theorem continuous_palette (j : ℕ) : Continuous (fun r : Run => palette r j) := by
  refine continuous_pi fun k => continuous_iff_continuousAt.mpr fun r => ?_
  apply (continuousAt_const (y := palette r j k)).congr
  filter_upwards [run_local r (max j k)] with t h
  let m := max j k
  have read (p : Run) : palette p j k = RunState.readRight (p.val m) j k := by
    simp [palette,RunState.readRight,m, (le_max_left j k).trans_lt (index_lt_size p (max j k)),
      (le_max_right j k).trans_lt (index_lt_len p (max j k))]
  rw [read r,read t,h]

def schedule (r : Run) : Schedule where
  slot := fun i => i+(r.val i).past
  zero := by simp [r.property.1]
  gap := fun i => by
    have hp : (r.val i).past < (r.val (i+1)).past := past_mono r (Nat.lt_succ_self i)
    change i+(r.val i).past+2 ≤ i+1+(r.val (i+1)).past
    omega

theorem gapCount_past (r : Run) (i : ℕ) : (schedule r).gapCount i = (r.val i).past := by
  simp [Schedule.gapCount,schedule]

theorem width_eq (r : Run) (i : ℕ) : (schedule r).width i = (r.val i).width := by
  simp [Schedule.width,gapCount_past,next_past,RunState.size]

def policy (r : Run) : Policy (schedule r) :=
  fun i A =>
    { toFun := fun j => Fin.cast (width_eq r i).symm ((r.val i).policy A (Fin.cast (width_eq r i) j))
      invFun := fun j => Fin.cast (width_eq r i).symm (((r.val i).policy A).symm (Fin.cast (width_eq r i) j))
      left_inv := by intro j; simp
      right_inv := by intro j; simp }

noncomputable def assembly (r : Run) : Row → Row :=
  markedAssembly (schedule r) (policy r) (labels r) (label_injective r)

theorem assembly_relation (r : Run) (a b : Row) :
    R (assembly r a) (assembly r b) ↔ R a b :=
  markedAssembly_relation _ _ (label_injective r) a b

theorem assembly_head (r : Run) (a b : Row) :
    (assembly r a).val 0 = (assembly r b).val 0 ↔ a.val 0 = b.val 0 :=
  markedAssembly_head _ _ (label_injective r) a b

theorem assembly_continuous (r : Run) : Continuous (assembly r) :=
  continuous_markedAssembly _ _ (label_injective r) (continuous_dictionary.comp
    (continuous_const.prodMk continuous_id))

end Run

namespace Schedule

theorem anchor_eq_of_agree_prefix {s t : Schedule} {j : ℕ}
    (h : ∀ i ≤ j, s.slot i = t.slot i) : s.anchor j = t.anchor j := by
  let i := s.anchor j
  have hi : i ≤ j := s.anchor_le j
  exact (t.anchor_eq (by rw [← h _ hi]; exact s.anchor_spec j)
    (fun k hk => by rw [← h _ (hk.le.trans hi)]; exact s.le_before_anchor hk)).symm

theorem address_eq_of_agree_prefix {s t : Schedule} {j : ℕ}
    (h : ∀ i ≤ j, s.slot i = t.slot i) : s.address j = t.address j := by
  have he := anchor_eq_of_agree_prefix h
  simp [address,← he,← h _ (s.anchor_le j)]

theorem palette_index_anchor {s : Schedule} {j k : ℕ} (h : s.address j = Sum.inr k) :
    s.gapIndex k = s.anchor j := by
  have hj : k+s.gapIndex k = j := by simpa [h,position] using s.position_rightInverse j
  have hi := s.anchor_le j
  have hk : j-s.anchor j = k := by
    by_cases hn : s.slot (s.anchor j) = j
    · simp [address,hn] at h
    · simpa [address,hn] using h
  omega

end Schedule

namespace RunState

def policyVal {n : ℕ} (r : RunState n) (A : Key n) (j : ℕ) : ℕ :=
  if hj : j < r.width then (r.policy A ⟨j,hj⟩).val else 0

end RunState

namespace Run

theorem reorder_eq_read (r : Run) (a : Row) (k : ℕ) :
    let i := (schedule r).blockNumber k
    reorder (schedule r) (policy r) a k =
      (r.val i).past + (r.val i).policyVal (cellKey a i) (k-(r.val i).past) := by
  let i := (schedule r).blockNumber k
  have h := ((schedule r).blockOffset k).isLt
  have hoff : ((schedule r).blockOffset k).val = k-(r.val i).past := by
    change k-(schedule r).gapCount i = k-(r.val i).past
    rw [gapCount_past]
  have hvalid : k-(r.val i).past < (r.val i).width := by rw [← hoff,← width_eq r i]; exact h
  change (schedule r).gapCount i +
    ((r.val i).policy (cellKey a i) (Fin.cast (width_eq r i) ((schedule r).blockOffset k))).val =
      (r.val i).past + (r.val i).policyVal (cellKey a i) (k-(r.val i).past)
  have he : Fin.cast (width_eq r i) ((schedule r).blockOffset k) =
    ⟨k-(r.val i).past,hvalid⟩ := Fin.ext hoff
  simp [gapCount_past,RunState.policyVal,hvalid,he]

theorem continuous_assembly_joint :
    Continuous (fun q : Run × Row => assembly q.1 q.2) := by
  refine (continuous_pi fun j => continuous_iff_continuousAt.mpr fun q => ?_).subtype_mk _
  change ContinuousAt (fun p : Run × Row =>
    labels p.1 (compiledWord (schedule p.1) (policy p.1) p.2 j)) q
  have hF := (eventually_all_finset (Finset.range (j+1))).mpr (fun i _ => run_local q.1 i)
  have hh := continuous_fst.continuousAt (x := q) hF
  have hloc : ∀ᶠ p : Run × Row in 𝓝 q, ∀ i ≤ j, p.1.val i = q.1.val i := by
    filter_upwards [hh] with p hp
    exact fun i hi => (show ∀ k ∈ Finset.range (j+1), p.1.val k = q.1.val k from hp) i
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  cases he : (schedule q.1).address j with
  | inl i =>
    have hc : Continuous (fun p : Run × Row => dictionary p.1 (p.2.val i)) :=
      continuous_dictionary.comp (continuous_fst.prodMk ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_snd)))
    apply (hc.continuousAt (x := q)).congr
    filter_upwards [hloc] with p hp
    have hs : (schedule p.1).address j = Sum.inl i :=
      (Schedule.address_eq_of_agree_prefix (fun k hk => by
        simp [schedule,hp k hk])).trans he
    simp [labels,compiledWord,hs]
  | inr k =>
    let i := (schedule q.1).blockNumber k
    have hi : i ≤ j := by
      have h1 := (schedule q.1).blockNumber_succ k
      have h2 := (schedule q.1).anchor_le j
      have h3 := Schedule.palette_index_anchor he
      omega
    let l := reorder (schedule q.1) (policy q.1) q.2 k
    have hc : Continuous (fun p : Run × Row => palette p.1 l) :=
      (continuous_palette l).comp continuous_fst
    apply (hc.continuousAt (x := q)).congr
    have hkey := continuous_snd.continuousAt (x := q) (cellKey_locally_constant q.2 i)
    filter_upwards [hloc,hkey] with p hp hkey
    change cellKey p.2 i = cellKey q.2 i at hkey
    have hslot (k : ℕ) (hk : k ≤ j) : (schedule p.1).slot k = (schedule q.1).slot k := by
      simp [schedule,hp k hk]
    have hs : (schedule p.1).address j = Sum.inr k := (Schedule.address_eq_of_agree_prefix hslot).trans he
    have hb : (schedule p.1).blockNumber k = i := by
      have hm := Schedule.anchor_eq_of_agree_prefix hslot
      have h1 := Schedule.palette_index_anchor hs
      have h2 := Schedule.palette_index_anchor he
      change (schedule p.1).gapIndex k - 1 = (schedule q.1).gapIndex k - 1
      rw [h1,hm,h2]
    have hr : reorder (schedule p.1) (policy p.1) p.2 k = l := by
      unfold l
      rw [reorder_eq_read,reorder_eq_read]
      change (p.1.val ((schedule p.1).blockNumber k)).past +
        (p.1.val ((schedule p.1).blockNumber k)).policyVal (cellKey p.2 ((schedule p.1).blockNumber k))
          (k-(p.1.val ((schedule p.1).blockNumber k)).past) =
        (q.1.val i).past + (q.1.val i).policyVal (cellKey q.2 i) (k-(q.1.val i).past)
      rw [hb,hkey,hp i hi]
    simp [labels,compiledWord,hs,hr]

end Run

end InvariantsUniversality.MarkedCompact
