import TailFormula1795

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

theorem tailIff (fn : SetFunction O U f) (gn : SetFunction O U g)
    {a b : ℕ} (eq : r.Equiv (rad N a b)) :
    Tail O U δ Z f g r ↔ ∃ t : ℕ, ∀ i ≥ t, ∀ j ≥ t,
      dist (sample p fn i) (sample p gn j) < dyad a b := by
  constructor
  · rintro ⟨x,hx,v⟩
    obtain ⟨l,el⟩ := N.enum _ hx
    exact ⟨l+1,fun i hi j hj => (nearIff p fn gn (.refl _) (.refl _) eq).mp
      (v _ (N.mem i) ((PSet.Mem.congr_left el).mpr ((N.lt _ _).mpr hi))
        _ (N.mem j) ((PSet.Mem.congr_left el).mpr ((N.lt _ _).mpr hj)))⟩
  rintro ⟨l,v⟩
  refine ⟨_,N.mem l,fun x hx u y hy w => ?_⟩
  obtain ⟨i,ei⟩ := N.enum _ hx
  obtain ⟨j,ej⟩ := N.enum _ hy
  exact (nearIff p fn gn ei ej eq).mpr (v i ((N.lt _ _).mp
    ((PSet.Mem.congr_right ei).mp u)).le j ((N.lt _ _).mp
      ((PSet.Mem.congr_right ej).mp w)).le)

theorem selfIff (fn : SetFunction O U f) :
    Close O U δ Z (N.tick 1) f f ↔ CauchySeq (sample p fn) := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro v ε h
    obtain ⟨k,hk⟩ := tiny h
    obtain ⟨t,u⟩ := (tailIff p fn fn (a := 1) (b := k) (.refl _)).mp (v _ (N.mem k))
    exact ⟨t,fun i hi j hj => (u i hi j hj).trans hk⟩
  intro v x hx
  obtain ⟨k,ek⟩ := N.enum _ hx
  exact (tailIff p fn fn (a := 1) (b := k) (pairSet_congr (.refl _) ek)).mpr
    (v _ (by unfold dyad; positivity))

variable {l l' : α} {fn : SetFunction O U f} {gn : SetFunction O U g}

theorem tailOf (hf : Tendsto (sample p fn) atTop (𝓝 l))
    (hg : Tendsto (sample p gn) atTop (𝓝 l')) {a b : ℕ}
    (eq : r.Equiv (rad N a b)) (h : dist l l' < dyad a b) : Tail O U δ Z f g r := by
  let ε := (dyad a b - dist l l')/2
  have pos : 0 < ε := half_pos (sub_pos.mpr h)
  obtain ⟨m,u⟩ := Metric.tendsto_atTop.mp hf ε pos
  obtain ⟨n,v⟩ := Metric.tendsto_atTop.mp hg ε pos
  apply (tailIff p fn gn eq).mpr
  refine ⟨max m n,fun i hi j hj => ?_⟩
  have s := u i ((le_max_left _ _).trans hi)
  have t := v j ((le_max_right _ _).trans hj)
  rw [dist_comm] at t
  unfold ε at s t
  linarith [dist_triangle (sample p fn i) l (sample p gn j),dist_triangle l l' (sample p gn j)]

theorem tailLe (hf : Tendsto (sample p fn) atTop (𝓝 l))
    (hg : Tendsto (sample p gn) atTop (𝓝 l')) {a b : ℕ}
    (eq : r.Equiv (rad N a b)) (h : Tail O U δ Z f g r) : dist l l' ≤ dyad a b := by
  obtain ⟨t,u⟩ := (tailIff p fn gn eq).mp h
  exact le_of_tendsto (hf.dist hg) (eventually_atTop.2 ⟨t,fun i hi => (u i hi i hi).le⟩)

theorem closeIff (hf : Tendsto (sample p fn) atTop (𝓝 l))
    (hg : Tendsto (sample p gn) atTop (𝓝 l')) :
    Close O U δ Z (N.tick 1) f g ↔ l = l' := by
  constructor
  · intro h
    by_contra ne
    obtain ⟨k,hk⟩ := tiny (dist_pos.mpr ne)
    exact (not_lt_of_ge (tailLe p hf hg (a := 1) (b := k) (.refl _) (h _ (N.mem k)))) hk
  rintro rfl x hx
  obtain ⟨k,eq⟩ := N.enum _ hx
  exact tailOf p hf hg (a := 1) (b := k) (pairSet_congr (.refl _) eq)
    (by rw [dist_self]; unfold dyad; positivity)

end IU1795.Ordinary.Cauchy
end
