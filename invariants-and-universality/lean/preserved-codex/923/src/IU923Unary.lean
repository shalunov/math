import IU923Base

/-! Unary coding of Baire space into the same Cantor space as the column
lemma. The image is the dense Gδ of sequences with arbitrarily late
delimiters. A finite-word criterion describes the graph. -/

open Set Filter Topology
open InvariantsUniversality.RowPermutation

namespace IU923

/-- A natural number is a run of zeros terminated by a one. -/
def unaryWord (s : List ℕ) : List Bool :=
  s.flatMap fun n => List.replicate n false ++ [true]

namespace Unary

def prefixBits (y : B) (n : ℕ) : List Bool :=
  unaryWord (List.ofFn fun i : Fin n => y i)

theorem prefix_succ (y : B) (n : ℕ) :
    prefixBits y (n+1) = prefixBits y n ++ (List.replicate (y n) false ++ [true]) := by
  unfold prefixBits unaryWord
  rw [List.ofFn_succ', List.concat_eq_append, List.flatMap_append]
  simp

theorem prefix_mono (y : B) {n m : ℕ} (h : n ≤ m) : prefixBits y n <+: prefixBits y m := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [prefix_succ]; exact ih.trans (List.prefix_append _ _)

/-- Starting place of the next unary block. -/
def start (y : B) (n : ℕ) := (prefixBits y n).length

theorem start_succ (y : B) (n : ℕ) : start y (n+1) = start y n + y n + 1 := by
  simp [start, prefix_succ, Nat.add_assoc]

theorem start_ge (y : B) (n : ℕ) : n ≤ start y n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [start_succ]; omega

theorem start_mono (y : B) {n m : ℕ} (h : n ≤ m) : start y n ≤ start y m :=
  (prefix_mono y h).length_le

theorem prefix_eq {y z : B} {n : ℕ} (h : z ∈ PiNat.cylinder y n) :
    prefixBits z n = prefixBits y n := by
  unfold prefixBits
  exact congrArg unaryWord (congrArg List.ofFn
    (funext fun i : Fin n => PiNat.mem_cylinder_iff.mp h i i.isLt))

end Unary

open Unary

/-- To read bit `i`, at most `i+1` blocks are needed. -/
def encodeB (y : B) : C := fun i =>
  (prefixBits y (i+1))[i]'(start_ge y (i+1))

theorem encodeB_prefix (y : B) (n i : ℕ) (hi : i < (prefixBits y n).length) :
    encodeB y i = (prefixBits y n)[i] := by
  rcases le_total (i+1) n with h | h
  · exact (prefix_mono y h).getElem (start_ge y (i+1))
  · exact ((prefix_mono y h).getElem hi).symm

theorem eq_encodeB_iff {x : C} {y : B} :
    x = encodeB y ↔ ∀ n, ∀ i : Fin (unaryWord (List.ofFn fun j : Fin n => y j)).length,
      x i = (unaryWord (List.ofFn fun j : Fin n => y j)).get i := by
  constructor
  · rintro rfl n i
    exact encodeB_prefix y n i i.isLt
  · intro h
    funext i
    exact h (i+1) ⟨i, start_ge y (i+1)⟩

namespace Unary

theorem block_value (y : B) (n i : ℕ) (hi : i ≤ y n) :
    encodeB y (start y n + i) = decide (i = y n) := by
  have hl : start y n + i < start y (n+1) := by rw [start_succ]; omega
  have h := (congrArg some (encodeB_prefix y (n+1) _ hl)).trans
    (List.getElem?_eq_getElem (l := prefixBits y (n+1)) (i := start y n + i) hl).symm
  unfold start at h
  rw [prefix_succ, List.getElem?_append,
    ite_eq_right (not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left,
    List.getElem?_append, List.length_replicate, List.getElem?_replicate] at h
  rcases hi.eq_or_lt with he | hlt
  · simpa [start, he] using h
  · simpa [start, hlt, hlt.ne] using h

/-- Completed blocks uniquely determine the corresponding entries. -/
theorem recover_prefix {y z : B} (n : ℕ)
    (h : encodeB z ∈ PiNat.cylinder (encodeB y) (start y n)) :
    z ∈ PiNat.cylinder y n := by
  induction n with
  | zero => exact PiNat.mem_cylinder_iff.mpr fun i hi => (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    have hp := ih (PiNat.cylinder_anti _ (start_mono y (Nat.le_succ n)) h)
    have hs : start z n = start y n := congrArg List.length (prefix_eq hp)
    have hn : z n = y n := by
      have he (i : ℕ) (hz : i ≤ z n) (hy : i ≤ y n) :
          decide (i = z n) = decide (i = y n) := by
        rw [← block_value z n i hz, ← block_value y n i hy, hs]
        exact PiNat.mem_cylinder_iff.mp h _ (by rw [start_succ]; omega)
      rcases le_total (z n) (y n) with hz | hy
      · simpa using he _ le_rfl hz
      · simpa [eq_comm] using he _ hy le_rfl
    refine PiNat.mem_cylinder_iff.mpr fun i hi => ?_
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with hi | hi
    · exact hi.symm ▸ hn
    · exact PiNat.mem_cylinder_iff.mp hp _ hi

theorem basic_neighborhood {α : Type} [TopologicalSpace α] [DiscreteTopology α]
    {V : Set (ℕ → α)} (ho : IsOpen V) {x : ℕ → α} (hx : x ∈ V) :
    ∃ n, PiNat.cylinder x n ⊆ V := by
  obtain ⟨_, ⟨a, n, rfl⟩, hxa, ha⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => α)).exists_subset_of_mem_open hx ho
  exact ⟨n, by rwa [PiNat.mem_cylinder_iff_eq.mp hxa]⟩

theorem self_mem {α : Type} (x : ℕ → α) (n : ℕ) : x ∈ PiNat.cylinder x n :=
  PiNat.mem_cylinder_iff_eq.mpr rfl

end Unary

theorem continuous_encodeB : Continuous encodeB := by
  refine continuous_def.mpr fun V ho => isOpen_iff_forall_mem_open.mpr fun y hy => ?_
  obtain ⟨n, hn⟩ := basic_neighborhood ho (show encodeB y ∈ V from hy)
  refine ⟨PiNat.cylinder y n, ?_, PiNat.isOpen_cylinder _ _ _, self_mem _ _⟩
  intro z hz
  apply hn
  refine PiNat.mem_cylinder_iff.mpr fun i hi => ?_
  have hyi := hi.trans_le (start_ge y n)
  have hzi := hi.trans_le (start_ge z n)
  rw [encodeB_prefix y n i hyi, encodeB_prefix z n i hzi]
  exact List.getElem_of_eq (prefix_eq hz) hzi

theorem isEmbedding_encodeB : IsEmbedding encodeB := by
  constructor
  · refine isInducing_iff_nhds.mpr fun y =>
      le_antisymm (map_le_iff_le_comap.mp (continuous_encodeB.tendsto y)) ?_
    intro V hv
    obtain ⟨U, huv, ho, hy⟩ := mem_nhds_iff.mp hv
    obtain ⟨n, hn⟩ := basic_neighborhood ho hy
    exact mem_comap.mpr ⟨PiNat.cylinder (encodeB y) (start y n),
      (PiNat.isOpen_cylinder _ _ _).mem_nhds (self_mem _ _),
      fun _ h => huv (hn (recover_prefix n h))⟩
  · intro z y h
    funext i
    have hm : encodeB z ∈ PiNat.cylinder (encodeB y) (start y (i+1)) := by
      rw [h]
      exact self_mem _ _
    exact PiNat.mem_cylinder_iff.mp (recover_prefix _ hm) i (Nat.lt_succ_self _)

/-- Every tail contains a delimiter precisely on the range of the coding. -/
theorem mem_range_encodeB_iff {x : C} :
    x ∈ range encodeB ↔ ∀ m : ℕ, ∃ i : ℕ, x (m+i) = true := by
  constructor
  · rintro ⟨y, rfl⟩ m
    have h := start_ge y m
    refine ⟨start y m + y m - m, ?_⟩
    rw [show m + (start y m + y m - m) = start y m + y m by omega,
      block_value y m (y m) le_rfl]
    simp
  · intro h
    let gap (m : ℕ) := Nat.find (h m)
    let p : ℕ → ℕ := Nat.rec 0 (fun _ m => m + gap m + 1)
    let y : B := fun n => gap (p n)
    have hp (n) : start y n = p n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [start_succ, ih]
    have hb (n i : ℕ) (hi : i ≤ y n) :
        encodeB y (start y n + i) = x (start y n + i) := by
      rw [block_value _ _ _ hi, hp]
      rcases hi.eq_or_lt with he | hlt
      · rw [he, decide_eq_true rfl]
        exact (Nat.find_spec (h (p n))).symm
      · rw [decide_eq_false hlt.ne]
        exact (Bool.eq_false_iff.mpr (Nat.find_min (h (p n)) hlt)).symm
    have hpre (n : ℕ) : ∀ i < start y n, encodeB y i = x i := by
      induction n with
      | zero =>
        change ∀ i < 0, _
        exact fun i hi => (Nat.not_lt_zero i hi).elim
      | succ n ih =>
        intro i hi
        by_cases hlt : i < start y n
        · exact ih i hlt
        · rw [start_succ] at hi
          have he := hb n (i - start y n) (by omega)
          rwa [Nat.add_sub_of_le (le_of_not_gt hlt)] at he
    exact ⟨y, funext fun i => hpre (i+1) i (start_ge y (i+1))⟩

theorem isGδ_range_encodeB : IsGδ (range encodeB) := by
  have he : range encodeB = ⋂ m : ℕ, ⋃ i : ℕ, {x : C | x (m+i) = true} := by
    ext x
    simp only [mem_range_encodeB_iff, mem_iInter, mem_iUnion, mem_ofPred_eq]
  rw [he]
  exact IsGδ.iInter_of_isOpen fun m => isOpen_iUnion fun i =>
    (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply (A := fun _ : ℕ => Bool) (m+i))

theorem dense_range_encodeB : Dense (range encodeB) := by
  refine dense_iff_inter_open.mpr fun U ho ⟨x,hx⟩ => ?_
  obtain ⟨n, hn⟩ := basic_neighborhood ho hx
  let z : C := fun i => if i < n then x i else true
  refine ⟨z, hn (PiNat.mem_cylinder_iff.mpr fun i hi => by simp [z, hi]),
    mem_range_encodeB_iff.mpr ?_⟩
  exact fun m => ⟨n, by simp [z, Nat.not_lt.mpr (Nat.le_add_left n m)]⟩

theorem residual_range_encodeB : range encodeB ∈ residual C :=
  residual_of_dense_Gδ isGδ_range_encodeB dense_range_encodeB

theorem tendsto_residual_encodeB : Tendsto encodeB (residual B) (residual C) := by
  apply le_countableGenerate_iff_of_countableInterFilter.mpr
  rintro V ⟨ho, hd⟩
  apply residual_of_dense_open (ho.preimage continuous_encodeB)
  refine dense_iff_inter_open.mpr fun U hu ⟨y, hy⟩ => ?_
  obtain ⟨n, hn⟩ := basic_neighborhood hu hy
  let D := PiNat.cylinder (encodeB y) (start y n)
  have hD : IsOpen D := PiNat.isOpen_cylinder _ _ _
  have hne := hd.inter_open_nonempty D hD ⟨_, self_mem _ _⟩
  obtain ⟨_, ⟨hd', hv⟩, z, rfl⟩ :=
    dense_range_encodeB.inter_open_nonempty _ (hD.inter ho) hne
  exact ⟨z, hn (recover_prefix n hd'), hv⟩

theorem nonmeagre_encodeB {A : Set B} (h : ¬ IsMeagre A) :
    ¬ IsMeagre (encodeB '' A) := by
  intro hm
  apply h
  have he : encodeB ⁻¹' (encodeB '' A)ᶜ ∈ residual B := tendsto_residual_encodeB hm
  rwa [preimage_compl, isEmbedding_encodeB.injective.preimage_image] at he

end IU923
