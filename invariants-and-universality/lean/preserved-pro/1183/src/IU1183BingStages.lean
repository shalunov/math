module
public import IU1183ShrinkDef
public import IU1183AvoidEmbedding
@[expose] public section
open Function Set Topology Filter
open scoped Cardinal lp ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe u v
set_option maxHeartbeats 1300000

open TopologicalSpace Metric
namespace Bing
variable {A : Type u} {B : Type v} [MetricSpace A] [MetricSpace B]

def mesh (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity
theorem mesh_small {ε : ℝ} (h : 0 < ε) : ∃ N, ∀ n ≥ N, mesh n < ε := by
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt h
  refine ⟨N,fun n hn => lt_of_le_of_lt ?_ hN⟩
  unfold mesh
  gcongr

structure Stage (A : Type u) (B : Type v) [MetricSpace A] [MetricSpace B] where
  e : A ≃ₜ A
  S : Set (B × B)
  closed : IsClosed S
  diag : ∀ b, S ∈ 𝓝 (b,b)

theorem closed_refine (R : Set (B × B)) (hR : ∀ b, R ∈ 𝓝 (b,b)) :
    ∃ S : Set (B × B), IsClosed S ∧ (∀ b, S ∈ 𝓝 (b,b)) ∧ S ⊆ R := by
  have sub : diagonal B ⊆ interior R := by
    rintro ⟨x,y⟩ (h : x = y)
    subst y
    exact mem_interior_iff_mem_nhds.mpr (hR x)
  obtain ⟨V,hV,hv,hr⟩ := normal_exists_closure_subset isClosed_diagonal isOpen_interior sub
  exact ⟨closure V,isClosed_closure,fun b =>
    mem_of_superset (hV.mem_nhds (hv (show (b,b) ∈ diagonal B from rfl))) subset_closure,
    hr.trans interior_subset⟩

/-- The first condition propagates admissible future values backwards.
The last condition controls the inverse over a neighborhood of each
target point and still holds after any allowed future changes. -/
def Step (p : A → B) (n : ℕ) (s t : Stage A B) : Prop :=
  (∀ x z, (p (t.e x),z) ∈ t.S → (p (s.e x),z) ∈ s.S) ∧
  (∀ z w, (z,w) ∈ t.S → dist z w < mesh n) ∧
  ∀ x y z w, (p (t.e x),z) ∈ t.S → (p (t.e y),w) ∈ t.S →
    (z,w) ∈ t.S → dist x y < mesh n

theorem next_stage {p : A → B} (h : Shrinks p) (n : ℕ) (s : Stage A B) :
    ∃ t : Stage A B, Step p n s t := by
  obtain ⟨T,hT,hstep⟩ := diagonal_two_steps s.S s.diag
  let U := {q : A × A | dist (s.e.symm q.1) (s.e.symm q.2) < mesh n}
  have hu : IsOpen U := isOpen_lt ((s.e.symm.continuous.comp continuous_fst).dist
    (s.e.symm.continuous.comp continuous_snd)) continuous_const
  obtain ⟨f,hf,hf'⟩ := h U (fun a => hu.mem_nhds (by
    change dist (s.e.symm a) (s.e.symm a) < mesh n
    rw [dist_self]; exact mesh_pos n)) (Prod.swap ⁻¹' T) (fun b =>
      continuous_swap.continuousAt (hT b))
  let e := s.e.trans f.symm
  have close (x : A) : (p (s.e x),p (e x)) ∈ T := by
    have hx : (p (f (f.symm (s.e x))),p (f.symm (s.e x))) ∈ T := hf (f.symm (s.e x))
    rwa [f.apply_symm_apply] at hx
  let W := {q : B × B | ∀ x y, p (e x) = q.1 → p (e y) = q.2 → dist x y < mesh n}
  have hw (b : B) : W ∈ 𝓝 (b,b) := by
    obtain ⟨V,hV,hsmall⟩ := hf' b
    refine mem_of_superset (prod_mem_nhds hV hV) ?_
    intro q hq x y hx hy
    have hd : dist (s.e.symm (f (f.symm (s.e x)))) (s.e.symm (f (f.symm (s.e y)))) < mesh n :=
      hsmall (e x) (e y) (hx.symm ▸ hq.1) (hy.symm ▸ hq.2)
    simpa only [f.apply_symm_apply,s.e.symm_apply_apply] using hd
  obtain ⟨V,hV,hpair⟩ := diagonal_two_steps W hw
  obtain ⟨K,hK,hpair'⟩ := diagonal_two_steps V hV
  let D := {q : B × B | dist q.1 q.2 < mesh n}
  have hd (b : B) : D ∈ 𝓝 (b,b) := by
    apply (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).mem_nhds
    exact (dist_self b).trans_lt (mesh_pos n)
  obtain ⟨S,hS,hdiag,hsub⟩ := closed_refine
    (T ∩ D ∩ K ∩ (Prod.swap ⁻¹' V)) (fun b => inter_mem
      (inter_mem (inter_mem (hT b) (hd b)) (hK b))
      (continuous_swap.continuousAt (hV b)))
  refine ⟨⟨e,S,hS,hdiag⟩,fun x z hx => hstep _ _ _ (close x) (hsub hx).1.1.1,
    fun z w hz => (hsub hz).1.1.2,?_⟩
  intro x y z w hx hy hzw
  have hm : (p (e x),p (e y)) ∈ W := hpair _ _ _
    (hpair' _ _ _ (hsub hx).1.2 (hsub hzw).1.2) (hsub hy).2
  exact hm x y rfl rfl

theorem stages {p : A → B} (h : Shrinks p)
    (R : Set (B × B)) (hR : ∀ b, R ∈ 𝓝 (b,b)) :
    ∃ s : ℕ → Stage A B, (s 0).e = Homeomorph.refl A ∧ (s 0).S ⊆ R ∧
      ∀ n, Step p n (s n) (s (n+1)) := by
  obtain ⟨S,hS,hD,hsub⟩ := closed_refine R hR
  choose next hn using next_stage h
  let s : ℕ → Stage A B := Nat.rec ⟨Homeomorph.refl A,S,hS,hD⟩ next
  exact ⟨s,rfl,hsub,fun n => hn n (s n)⟩

#print axioms stages
end Bing
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

