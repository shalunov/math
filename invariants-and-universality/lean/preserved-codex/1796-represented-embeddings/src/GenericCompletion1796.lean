import WorldTables1796

/-! Completion over the internal cuts, with quotient-membership codes for
the approximating array. The ambient completion supplies limits only. -/
noncomputable section
namespace IU1796
open Filter Topology Cardinal IU1794.Extension UniformSpace ClarksonHost
universe u v

attribute [local instance] realSpace restricted codedSpace

variable {A B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {F : Subfield ℝ} {D : Type v} [NormedAddCommGroup D] [NormedSpace ℚ D]

def Sequence (P : Presentation G A D) (S : Submodule F (Completion D)) (x : ℕ → S) : Prop :=
  ∃ a : ℕ → Trace M A, NamedStream G a ∧
    ∀ n, Tendsto (fun k => P.atLabel (a (Nat.pair n k))) atTop (𝓝 (x n).val)

def Completes (P : Presentation G A D) (S : Submodule F (Completion D)) : Prop :=
  (∀ x, x ∈ S ↔ ∃ a, NamedStream G a ∧ Tendsto (P.atLabel ∘ a) atTop (𝓝 x)) ∧
  (∃ hd : ∀ x : D, (x : Completion D) ∈ S, DenseRange (fun i => (⟨P.atLabel i,hd (P.d i)⟩ : S))) ∧
  ∀ x : ℕ → S, Sequence P S x → CauchySeq x → ∃! z, Tendsto x atTop (𝓝 z)

theorem named_complete (A : Type u) :
    ∀ᶠ M in club, ∀ G : Generic M B,
    ∀ (D : Type v) [NormedAddCommGroup D] [NormedSpace ℚ D] (P : Presentation G A D)
      (F : Subfield ℝ) (S : Submodule F (Completion D)),
      (∀ x, x ∈ S ↔ P.Represents x) → (∀ x : D, (x : Completion D) ∈ S) → Completes P S := by
  filter_upwards [internal_complete.{u,v} (B := B) A,stream_iff (B := B) A]
    with M lim code G D _ _ P F S hs hd
  refine ⟨fun x => (hs x).trans (exists_congr fun a => and_congr_left' (code G a)),
    ⟨hd,coded_density P S hs hd⟩,?_⟩
  rintro x ⟨a,ha,hx⟩ hc
  have e : CauchySeq (fun n => (x n).val) := by
    simpa only [Metric.cauchySeq_iff,Subtype.dist_eq] using hc
  obtain ⟨z,hz,t⟩ := lim G D P _ ⟨a,(code G a).mpr ha,hx⟩ e
  let y : S := ⟨z,(hs z).mpr hz⟩
  have ty : Tendsto x atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have tt := tendsto_iff_dist_tendsto_zero.mp t
    exact tt
  exact ⟨y,ty,fun _ g => tendsto_nhds_unique g ty⟩

def Analysis (G : Generic M B) (κ θ : Cardinal.{u}) : Prop :=
  ∃ (h : Model G κ θ) (sl : Slots M B) (F : Subfield ℝ)
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G),
    (∀ w, SingleCut h sl w ↔ ∃ x : F, repr h sl hf x = w) ∧
    (∀ x y : F, x ≤ y ↔ ∀ z, Belongs z (repr h sl hf x) → Belongs z (repr h sl hf y)) ∧
    (∀ w, ArrayCut h sl w → ∃ s, Cells h sl w s ∧
      (RatCauchy s → ∃! x : F, Tendsto s atTop (𝓝 x.val))) ∧
    Suprema G ∧
    ∀ (D : Type v) [NormedAddCommGroup D] [NormedSpace ℚ D] (P : Presentation G (IU1631.Color κ) D),
    ∃ (S : Submodule F (Completion D)) (hn : ∀ x : S, ‖x‖ ∈ F),
      Completes P S ∧
      ∀ (p : F) (hp : 2 < p), Law hf pw hn p (pos_of_two hp) ↔ Clarkson p.val D

theorem analysis (κ θ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M B, Model G κ θ → Analysis.{u,v} G κ θ := by
  filter_upwards [slots (B := B),realField (B := B),powers (B := B),converges (B := B),
    suprema (B := B),trace_space.{u,v} (B := B) (IU1631.Color κ),
    named_complete.{u,v} (B := B) (IU1631.Color κ)]
    with M sl f pow c s t m G h
  obtain ⟨F,hf⟩ := f G
  refine ⟨h,sl,F,hf,pow G,all_scalars h sl hf,order_repr h sl hf,
    internal_limit h sl hf (c G),s G,?_⟩
  intro D _ _ P
  obtain ⟨S,hs,hd,hn⟩ := t G F hf D P
  exact ⟨S,hn,m G D P F S hs hd,law_iff hf (pow G) S hd hn⟩

end IU1796
