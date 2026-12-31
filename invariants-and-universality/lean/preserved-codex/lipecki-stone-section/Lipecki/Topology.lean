import Lipecki.Stone

open Set Filter Topology
noncomputable section
namespace Lipecki

instance : TotallySeparatedSpace X := by
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro x y h
  rcases classify x with rfl | ⟨n,rfl⟩
  · rcases classify y with rfl | ⟨n,rfl⟩
    · exact (h rfl).elim
    · exact ⟨_,(isolated n).compl,h,fun e => e rfl⟩
  exact ⟨_,isolated n,rfl,Ne.symm h⟩

example : ZeroDimensionalSpace X := inferInstance
example : ZeroDimensionalSpace S := inferInstance

def index (b : Bool) (n : ℕ) := if b then 2*n else 2*n+1
@[simp] theorem index_true (n : ℕ) : index true n = 2*n := rfl
@[simp] theorem index_false (n : ℕ) : index false n = 2*n+1 := rfl
@[simp] theorem tag_index (b : Bool) (n : ℕ) : tag (index b n) = b := by cases b <;> simp

theorem index_limit (b : Bool) : Tendsto (index b) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro n
  change n ≤ index b n
  unfold index
  split <;> omega

theorem point_subseq (b : Bool) :
    Tendsto (fun n => point (index b n)) atTop (𝓝 infinity) :=
  point_limit.comp (index_limit b)

theorem atom_subseq (b : Bool) :
    Tendsto (fun n => atom (index b n)) atTop (𝓝 (endPt b)) := by
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n => (point (index b n),tag (index b n))) atTop (𝓝 (infinity,b))
  simp only [tag_index]
  exact (point_subseq b).prodMk_nhds tendsto_const_nhds

theorem endPt_ne : endPt true ≠ endPt false := by
  intro h
  have v : true = false := congrArg color h
  cases v

theorem no_section : ¬∃ s : C(X,S), Function.RightInverse s p := by
  rintro ⟨s,h⟩
  have e (b : Bool) : s infinity = endPt b := by
    have l : Tendsto (fun n => s (point (index b n))) atTop (𝓝 (s infinity)) :=
      (s.continuous.tendsto _).comp (point_subseq b)
    have f (n : ℕ) : s (point n) = atom n := unique_fiber (h _)
    simp only [f] at l
    exact tendsto_nhds_unique l (atom_subseq b)
  exact endPt_ne ((e true).symm.trans (e false))

theorem eventual_clopen {Z : Type*} [TopologicalSpace Z] {a : ℕ → Z} {x : Z}
    {U : Set Z} (h : IsClopen U) (t : Tendsto a atTop (𝓝 x)) :
    ∀ᶠ n in atTop, a n ∈ U ↔ x ∈ U := by
  by_cases e : x ∈ U
  · filter_upwards [t.eventually_mem (h.2.mem_nhds e)] with n hn
    exact iff_of_true hn e
  filter_upwards [t.eventually_mem (h.compl.2.mem_nhds e)] with n hn
  exact iff_of_false hn e

theorem finite_clopen {Z : Type*} [TopologicalSpace Z] {a : ℕ → Z}
    (i : ∀ n, IsClopen ({a n} : Set Z)) {s : Set ℕ} (h : s.Finite) :
    IsClopen (a '' s) := by
  have e : a '' s = ⋃ n ∈ s, {a n} := by ext; simp [eq_comm]
  rw [e]
  exact h.isClopen_biUnion (fun n _ => i n)

end Lipecki
