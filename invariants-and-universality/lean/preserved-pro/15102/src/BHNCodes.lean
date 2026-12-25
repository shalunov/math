import BHNLeast
import LevelDivisionBorelOperationsExact

/-!
Use zero-padded tuples with two natural-number indices. The normal
representatives form a Borel subset of a fixed standard Borel space.
-/
namespace Blocks.Names
open InvariantsUniversality.LevelDivision.Code

abbrev RawName := (ℕ × ℕ) × (ℕ → ℝ)

noncomputable def put (m : ℕ) (v : Tuple m) (j : ℕ) : RawName :=
  ((m,j),fun i => if h : i < m then v ⟨i,h⟩ else 0)

def cut (m : ℕ) (x : RawName) : Tuple m := fun i => x.2 i.val

theorem cut_put (m : ℕ) (v : Tuple m) (j : ℕ) : cut m (put m v j) = v :=
  funext fun i => dite_eq_left i.isLt

theorem put_meas (m j : ℕ) : Measurable (fun v => put m v j) := by
  unfold put
  refine measurable_const.prodMk (Measurable.of_eval fun i => ?_)
  by_cases h : i < m
  · simp only [dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [dite_eq_right h]
    exact measurable_const

theorem cut_meas (m : ℕ) : Measurable (cut m) :=
  Measurable.of_eval fun i => (measurable_pi_apply i.val).comp measurable_snd

theorem reindex_meas {m l : ℕ} (a : Fin l → Fin m) :
    Measurable (fun v : Tuple m => v ∘ a) :=
  Measurable.of_eval fun i => measurable_pi_apply (a i)

variable {Q : Type} (c : Cover Q)

def Test : Prop := ∀ m l i j, MeasurableSet {p : Tuple m × Tuple l | c m p.1 i = c l p.2 j}

theorem match_meas (ht : Test c) (m l j i : ℕ) (a : Fin l → Fin m) :
    MeasurableSet {v : Tuple m | c m v j = c l (v ∘ a) i} :=
  (measurable_id.prodMk (reindex_meas a)) (ht m l j i)

theorem normal_meas (ht : Test c) (m j : ℕ) :
    MeasurableSet {v : Tuple m | Normal c m v j} := by
  have ho : MeasurableSet {v : Tuple m | StrictMono v} := by
    change MeasurableSet {v : Tuple m | ∀ i k, i < k → v i < v k}
    refine measurable_forall _ (fun i => measurable_forall _ fun k => ?_)
    by_cases h : i < k
    · simp only [h,true_implies]
      exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply k)
    · simp [h]
  refine ho.inter (MeasurableSet.inter (measurable_forall _ fun l => ?_)
    (measurable_forall _ fun i => ?_))
  · by_cases h : l < m
    · simp only [h,true_implies]
      exact measurable_forall _ fun a => measurable_forall _ fun i =>
        (match_meas c ht m l j i a).compl
    · simp [h]
  · by_cases h : i < j
    · simp only [h,true_implies]
      exact (match_meas c ht m m j i id).compl
    · simp [h]

def canonical : Set RawName :=
  ⋃ m, ⋃ j, (fun v => put m v j) '' {v : Tuple m | Normal c m v j}

theorem canonical_meas (ht : Test c) : MeasurableSet (canonical c) := by
  refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun j => ?_
  have hi : Function.Injective (fun v => put m v j) :=
    Function.LeftInverse.injective (g := cut m) fun v => cut_put m v j
  exact ((put_meas m j).measurableEmbedding hi).measurableSet_image' (normal_meas c ht m j)

def read (x : RawName) : Q := c x.1.1 (cut x.1.1 x) x.1.2

theorem read_put (m : ℕ) (v : Tuple m) (j : ℕ) : read c (put m v j) = c m v j := by
  change c m (cut m (put m v j)) j = _
  rw [cut_put]

theorem canon_iff {x : RawName} :
    x ∈ canonical c ↔ ∃ m j v, Normal c m v j ∧ put m v j = x := by
  simp only [canonical,Set.mem_iUnion,Set.mem_image,Set.mem_ofPred_eq]

theorem read_bijective (onto : ∀ x, ∃ m v j, c m v j = x)
    (hin : Inter c) (rc : Recode c) :
    Function.Bijective (fun x : canonical c => read c x.val) := by
  constructor
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    obtain ⟨m,j,v,hv,rfl⟩ := (canon_iff c).mp hx
    obtain ⟨l,i,w,hw,rfl⟩ := (canon_iff c).mp hy
    apply Subtype.ext
    exact unique c put hin rc hv hw ((read_put c m v j).symm.trans (h.trans (read_put c l w i)))
  · intro x
    obtain ⟨m,v,j,hn,hx⟩ := exists_normal c onto rc x
    exact ⟨⟨_,(canon_iff c).mpr ⟨m,j,v,hn,rfl⟩⟩,(read_put c m v j).trans hx⟩

end Blocks.Names
