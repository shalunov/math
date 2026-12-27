import Approximation1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}} {α : Type (u+2)} [NormedAddCommGroup α]
open Filter Topology

variable (p : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α))
variable {C₀ : S.{u}} (q : Seqs p C₀)
variable (L : Classes p q X)
variable (d₀ : Evaluation V N X P₀ E₀ A₀ I₀ Y D₀ (normAddGroupNorm α))

def InternallyComplete (V : S.{u}) (N : Clock O) (X D₀ Y : S.{u}) :=
  ∀ h ∈ V, SetFunction O X h → Close O X D₀ Y (N.tick 1) h h → ∃ d ∈ X,
    ∀ n k, 0 < n → ∃ t ∈ O, ∀ i ∈ O, t ∈ i →
      ∀ x, pairSet i x ∈ h → below D₀ Y d x (rad N n k)

theorem decay {x y : ℕ → α} {l : α} (u : Tendsto x atTop (𝓝 l))
    (r : ∀ i, dist (x i) (y i) < dyad 1 i) : Tendsto y atTop (𝓝 l) := by
  apply Metric.tendsto_atTop.mpr
  intro ε pos
  obtain ⟨t,h⟩ := Metric.tendsto_atTop.mp u _ (half_pos pos)
  obtain ⟨k,b⟩ := tiny (half_pos pos)
  refine ⟨max t k,fun i hi => ?_⟩
  have lt := h i ((le_max_left _ _).trans hi)
  have le : dyad 1 i ≤ dyad 1 k := by
    unfold dyad
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) ((le_max_right _ _).trans hi))
  have v := (r i).trans_le le
  rw [dist_comm] at v
  linarith [dist_triangle (y i) (x i) l]

theorem complete [CompleteSpace α] (c : Frame V m) (choice : InternalChoice V)
    (eq : d₀.val = L.val) : InternallyComplete V N X D₀ Y := by
  intro h hh hn close
  obtain ⟨l,t⟩ := cauchySeq_tendsto_of_complete ((selfIff d₀ hn).mp close)
  obtain ⟨f,hf,fn,r⟩ := approximate p q L d₀ c choice eq hh hn
  obtain ⟨d,hd,_,a⟩ := realize p q L hf fn (decay t r)
  refine ⟨_,hd,fun n k hn' => ?_⟩
  obtain ⟨s,v⟩ := Metric.tendsto_atTop.mp t (dyad n k) (by unfold dyad; positivity)
  refine ⟨_,N.mem s,fun i hi u x e => (readsBelow d₀ hd (typed hn e).2 n k).mpr ?_⟩
  obtain ⟨j,b⟩ := N.enum _ hi
  change ‖d₀.val d - d₀.val x‖ < _
  rw [← dist_eq_norm, ofEdge d₀ hn b e, dist_comm,show d₀.val d = l by rw [eq,a]]
  exact v _ ((N.lt _ _).mp ((PSet.Mem.congr_right b).mp u)).le

def DenseGraph (U X E : S.{u}) (N : Clock O) (D₀ Y : S.{u}) :=
  ∀ a ∈ X, ∀ n k, 0 < n → ∃ x ∈ U, ∃ b ∈ X, pairSet x b ∈ E ∧ below D₀ Y a b (rad N n k)

theorem density (eq : d₀.val = L.val) (fn : SetFunction U X g)
    (r : ∀ a d, pairSet a d ∈ g → L.val d = p.val a) : DenseGraph U X g N D₀ Y := by
  intro a ha n k pos
  obtain ⟨x,hx,h⟩ := dense p q L ha (ε := dyad n k) (by unfold dyad; positivity)
  obtain ⟨b,hb,v⟩ := (fn.2 _ hx).1
  refine ⟨x,hx,b,hb,v,(readsBelow d₀ ha hb n k).mpr ?_⟩
  change ‖d₀.val a - d₀.val b‖ < _
  rw [← dist_eq_norm,eq,r _ _ v]
  exact h

end IU1795.Ordinary.Cauchy
end
