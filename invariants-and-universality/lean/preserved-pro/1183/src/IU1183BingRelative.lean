module
public import IU1183ShrinkFix
public import IU1183Bing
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

/-- A relative stage keeps every previously fixed point of L. -/
theorem fixed_step {p : A → B} {L : Set A} (h : ShrinksFix p L) (n : ℕ)
    (s : Stage A B) : ∃ t : Stage A B, Step p n s t ∧ ∀ x ∈ L, s.e x = x → t.e x = x := by
  obtain ⟨T,hT,hstep⟩ := diagonal_two_steps s.S s.diag
  let U := {q : A × A | dist (s.e.symm q.1) (s.e.symm q.2) < mesh n}
  have hu : IsOpen U := isOpen_lt ((s.e.symm.continuous.comp continuous_fst).dist
    (s.e.symm.continuous.comp continuous_snd)) continuous_const
  obtain ⟨f,hfix,hf,hf'⟩ := h U (fun a => hu.mem_nhds (by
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
  have fix (x : A) (hx : x ∈ L) (he : s.e x = x) : e x = x := by
    change f.symm (s.e x) = x
    rw [he]
    exact f.symm_apply_eq.mpr (hfix hx).symm
  refine ⟨⟨e,S,hS,hdiag⟩,⟨fun x z hx => hstep _ _ _ (close x) (hsub hx).1.1.1,
    fun z w hz => (hsub hz).1.1.2,?_⟩,fix⟩
  intro x y z w hx hy hzw
  have hm : (p (e x),p (e y)) ∈ W := hpair _ _ _
    (hpair' _ _ _ (hsub hx).1.2 (hsub hzw).1.2) (hsub hy).2
  exact hm x y rfl rfl

theorem fixed_stages {p : A → B} {L : Set A} (h : ShrinksFix p L)
    (R : Set (B × B)) (hR : ∀ b, R ∈ 𝓝 (b,b)) :
    ∃ s : ℕ → Stage A B, (s 0).e = Homeomorph.refl A ∧ (s 0).S ⊆ R ∧
      (∀ n, Step p n (s n) (s (n+1))) ∧ ∀ n, Set.EqOn (s n).e id L := by
  obtain ⟨S,hS,hD,hsub⟩ := closed_refine R hR
  choose next hn using fixed_step h
  let s : ℕ → Stage A B := Nat.rec ⟨Homeomorph.refl A,S,hS,hD⟩ next
  refine ⟨s,rfl,hsub,fun n => (hn n (s n)).1,?_⟩
  intro n x hx
  induction n with
  | zero => rfl
  | succ n ih => exact (hn n (s n)).2 x hx ih

theorem relative_metric_approx {p : A → B} {T : Set A} [CompleteSpace A] [CompleteSpace B]
    (h : ShrinksFix p T) (hc : Continuous p) (hs : Surjective p)
    (R : Set (B × B)) (hR : ∀ b, R ∈ 𝓝 (b,b)) :
    ∃ f : A ≃ₜ B, (∀ a, (p a,f a) ∈ R) ∧ Set.EqOn f p T := by
  obtain ⟨s,he,hr,hstep,hfix⟩ := fixed_stages h R hR
  obtain ⟨g,hg,had⟩ := limit_stage hc hstep
  have hem := closed_embedding hg (fun z _ hε => inverse_small hstep had z hε)
  have hd : DenseRange g := by
    intro z
    obtain ⟨x,rfl⟩ := hs z
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := mesh_small hε
    obtain ⟨y,rfl⟩ := (s (n+1)).e.surjective x
    exact ⟨_,mem_range_self y,((hstep n).2.1 _ _ (had (n+1) y)).trans (hn _ le_rfl)⟩
  have surj : Surjective g := fun z => by
    change z ∈ range g
    rw [← hem.isClosed_range.closure_eq]
    exact hd z
  refine ⟨hem.isEmbedding.toHomeomorphOfSurjective surj,fun a => ?_,?_⟩
  · have hz := hr (had 0 a)
    rw [he] at hz
    exact hz
  intro x hx
  change g x = p x
  by_contra heq
  obtain ⟨n,hn⟩ := mesh_small (dist_pos.mpr (Ne.symm heq))
  have rel := had (n+1) x
  rw [show (s (n+1)).e x = x from hfix _ hx] at rel
  exact (((hstep n).2.1 _ _ rel).trans (hn _ le_rfl)).false
end Bing

/-- A surjection satisfying the relative shrinking condition can be approximated
by homeomorphisms agreeing with the given map throughout the fixed set. -/
theorem ShrinksFix.approx {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [IsCompletelyMetrizableSpace A] [IsCompletelyMetrizableSpace B] {p : A → B} {T : Set A}
    (h : ShrinksFix p T) (hc : Continuous p) (hs : Surjective p)
    (R : Set (B × B)) (hR : ∀ b, R ∈ 𝓝 (b,b)) :
    ∃ f : A ≃ₜ B, (∀ a, (p a,f a) ∈ R) ∧ Set.EqOn f p T := by
  let := upgradeIsCompletelyMetrizable A
  let := upgradeIsCompletelyMetrizable B
  exact Bing.relative_metric_approx h hc hs R hR

#print axioms Bing.fixed_stages
#print axioms ShrinksFix.approx
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

