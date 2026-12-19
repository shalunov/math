module
public import Fiber8
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI.Count.HP.Local

variable {n p : ℕ} {S : Set (Space n)} {f : Space n → ℝ}

def Graph (S : Set (Space n)) (f : Space n → ℝ) := Binary (fun x t => x ∈ S ∧ f x = t)

theorem restrict_graph {T : Set (Space n)} (hf : Graph S f) (ht : Def T) (h : T ⊆ S) :
    Graph T f := by
  intro α U x t hx ha
  exact ((at_tuple ht hx).conj (hf hx ha)).congr
    fun _ => ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,h e.1,e.2⟩⟩

def failure (S : Set (Space n)) (f : Space n → ℝ) :=
  {x ∈ S | ¬ContinuousWithinAt f S x}

theorem failure_def (hs : Def S) (hf : Graph S f) : Def (failure S f) := by
  let R := fun (x : Space n) (t : ℝ) (e : ℝ) (d : ℝ) =>
    0 < d ∧ ∀ y : Space n, ∀ b : ℝ, (y ∈ S ∧ f y = b) → box y x d → dist b t < e
  have hr {α : Type} {U : Set (α → ℂ)}
      {x : α → Space n} {t e d : α → ℝ} (hx : Tuple U x)
      (ht : Term U t) (he : Term U e) (hd : Term U d) :
      Pred U (fun a => R (x a) (t a) (e a) (d a)) := by
    refine (lt (lit 0) hd).conj ?_
    apply allV (fun a y => ∀ b, (y ∈ S ∧ f y = b) → box y (x a) (d a) → dist b (t a) < e a)
    apply allR (fun (a : α × Point n) b =>
      (readV a.2 ∈ S ∧ f (readV a.2) = b) → box (readV a.2) (x a.1) (d a.1) →
      dist b (t a.1) < e a.1)
    have b := read_tuple (extra U n) 1 0
    have y := wv (read_tuple U n) 1
    exact impl (hf y b) (impl (box_form y (wv (wv hx n) 1) (wc (wc hd n) 1))
      (close b (wc (wc ht n) 1) (wc (wc he n) 1)))
  let C := fun (x : Space n) => ∃ t, (x ∈ S ∧ f x = t) ∧ ∀ e > 0, ∃ d, R x t e d
  have hc : Pred (vars n) C := by
    apply exR (fun x t => (x ∈ S ∧ f x = t) ∧ ∀ e > 0, ∃ d, R x t e d)
    have x := wv (identity n) 1
    have t := read_tuple (vars n) 1 0
    refine (hf x t).conj ?_
    apply allR (fun (a : Space n × Point 1) e => 0 < e → ∃ d, R a.1 (readV a.2 0) e d)
    have e := read_tuple (extra (vars n) 1) 1 0
    refine impl (lt (lit 0) e) ?_
    apply exR (fun (a : (Space n × Point 1) × Point 1) d =>
      R a.1.1 (readV a.1.2 0) (readV a.2 0) d)
    exact hr (wv (wv x 1) 1) (wc (wc t 1) 1) (wc e 1) (read_tuple _ 1 0)
  apply (Form.conj hs hc.neg).congr
  intro x
  refine and_congr_right fun hx => not_congr ?_
  rw [Metric.continuousWithinAt_iff]
  constructor
  · rintro ⟨t,⟨_,rfl⟩,h⟩ ε hε
    obtain ⟨δ,hδ,he⟩ := h ε hε
    exact ⟨δ,hδ,fun y hy hne => he y _ ⟨hy,rfl⟩ ((box_iff hδ).mpr hne)⟩
  intro h
  refine ⟨_,⟨hx,rfl⟩,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,he⟩ := h ε hε
  refine ⟨δ,hδ,?_⟩
  rintro y _ ⟨hy,rfl⟩ hy'
  exact he hy ((box_iff hδ).mp hy')

def off (S : Set (Space n)) (f : Space n → ℝ) (i : ℕ × ℚ) (a b : ℚ) :=
  {x ∈ S | x ∈ basic n i ∧ f x ∉ Ioo (a:ℝ) b}

theorem off_def (hf : Graph S f) (i : ℕ × ℚ) (a b : ℚ) : Def (off S f i a b) := by
  let P := fun x t => (x ∈ S ∧ f x = t) ∧ x ∈ basic n i ∧ t ∉ Ioo (a:ℝ) b
  have h : Pred (vars n) (fun x => ∃ t, P x t) := by
    apply exR P
    have t := read_tuple (vars n) 1 0
    exact (hf (wv (identity n) 1) t).conj ((wp (basic_def n i) 1).conj
      ((lt (lit a) t).conj (lt t (lit b))).neg)
  apply h.congr
  intro x
  exact ⟨by rintro ⟨_,⟨h,rfl⟩,e⟩; exact ⟨h,e⟩,fun h => ⟨_,⟨h.1,rfl⟩,h.2⟩⟩

/-- Discontinuities drop dimension even when the original domain has
empty ambient interior. Work over an arbitrary coordinate projection. -/
theorem failure_lower (u : Unary) (hs : Def S) (hf : Graph S f) (hd : DimLE p S) :
    Lower p (failure S f) := by
  intro s
  let π := fun x : Space n => x ∘ s
  have hπ : Continuous π := continuous_pi fun i => continuous_apply (s i)
  have ht : ∀ᶠ z in residual (Space p), ∀ (i : ℕ × ℚ) (a b : ℚ),
      z ∈ closure (π '' off S f i a b) → z ∈ π '' off S f i a b :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun a =>
      eventually_countable_forall.mpr fun b =>
        stable (thin_all u p) (proj_form (off_def hf i a b) s)
  by_contra hn
  obtain ⟨z,hz,hfin,h⟩ := inside_residual isOpen_interior
    (nonempty_iff_ne_empty.mpr hn) ((projected_finite u hs hd s).and ht)
  obtain ⟨x,⟨hx,hbad⟩,ex⟩ := interior_subset hz
  have ho := (hfin.sdiff (t := {x})).isClosed.isOpen_compl
  obtain ⟨i,hix,hi⟩ := basic_inside (ho.mem_nhds
    (show x ∈ (slice S s z \ {x})ᶜ from fun e => e.2 rfl))
  apply hbad
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show f x - ε < f x by linarith)
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show f x < f x + ε by linarith)
  have hmiss : z ∉ closure (π '' off S f i a b) := by
    intro hcl
    obtain ⟨y,⟨hy,hy',hne⟩,ey⟩ := h i a b hcl
    have e : y = x := by
      by_contra hneq
      exact hi hy' ⟨⟨hy,ey⟩,hneq⟩
    exact hne (e.symm ▸ (show f x ∈ Ioo (a:ℝ) b from ⟨ha',hb⟩))
  have hn' : x ∈ π ⁻¹' (closure (π '' off S f i a b))ᶜ := by
    change π x ∉ _
    rw [show π x = z from ex]
    exact hmiss
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp
    ((inter_mem (isOpen_ball.mem_nhds hix)) ((isClosed_closure.isOpen_compl.preimage hπ).mem_nhds hn'))
  refine ⟨δ,hδ,?_⟩
  intro y hy hy'
  have hu := hh (show y ∈ ball x δ from hy')
  have hv : f y ∈ Ioo (a:ℝ) b := by
    by_contra hh'
    exact hu.2 (subset_closure ⟨y,⟨hy,hu.1,hh'⟩,rfl⟩)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hv.1,hv.2]

end EAC.ResultI.Count.HP.Local
end
