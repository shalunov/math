import IU13BVisibleFounded

namespace IU13B1.VisibleOrder
open IU13B1.Views
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}

open IU13B1.Towers IU13B.ModelBT.Wadge.Safety
variable {B₀ V₀ J₀ μ₀ ξ η γ i₁ q₀ z₀ z₁ : M.obj}


variable {F₀ G₀ D₀ H₀ L₀ L N : M.obj}

open IU13B1.Clock IU13B2.Dyadic
variable {i₂ i₃ y₀ y₁ y₂ W₀ W₁ W₂ j₀ j₁ f₁ f₂ φ χ l τ ψ σ θ : M.obj}

open IU13B.ModelBT.Wadge.Projective.Candidate
variable {c m q' s' t' n' x' a' b' : M.obj}

theorem Ordered.not_self_pair (o : Ordered M R) (hi : M.mem i M.omega) : ¬M.atPair R i i := by
  obtain ⟨x,v⟩ := Candidate.total o.founded hi
  intro p
  obtain ⟨y,t,k⟩ := (v.children hi).1 _ hi p
  obtain rfl := Candidate.unique o.founded hi v t
  exact not_self M _ k

theorem Ordered.ext (o : Ordered M R) : Extensional M R := by
  intro i j hi hj g
  by_contra ne
  rcases o.linear _ _ hi hj ne with l|l
  · exact o.not_self_pair hi ((g _ hi).mpr l)
  exact o.not_self_pair hj ((g _ hj).mp l)

theorem Ordered.number (o : Ordered M R) : ∃ f T, M.Map f M.omega T ∧ M.mem T M.omegaOne ∧
    ∀ i j, M.mem i M.omega → M.mem j M.omega →
      (M.mem (M.app f i) (M.app f j) ↔ M.atPair R i j) := by
  obtain ⟨f,T,c,inj⟩ := Candidate.collapse o.founded o.ext
  have onto : M.Onto f M.omega T := by
    intro x h
    obtain ⟨i,a,b⟩ := c.2.1 _ h
    exact ⟨i,a,map_at c.1 b⟩
  have r (i j) (hi : M.mem i M.omega) (hj : M.mem j M.omega) :=
    (c.2.2.2 _ _ _ _ hi hj (c.1.2 _ hi).2 (c.1.2 _ hj).2).symm
  have ord : M.Ordinal T := by
    refine ⟨c.2.2.1,?_,?_⟩
    · intro x hx y hy z hz
      have hy' := c.2.2.1 _ hx _ hy
      have hz' := c.2.2.1 _ hy' _ hz
      obtain ⟨i,a,rfl⟩ := onto _ hx
      obtain ⟨j,b,rfl⟩ := onto _ hy'
      obtain ⟨k,d,rfl⟩ := onto _ hz'
      exact (r _ _ d a).mpr (o.trans _ _ _ d b a ((r _ _ d b).mp hz) ((r _ _ b a).mp hy))
    intro x y hx hy
    obtain ⟨i,a,rfl⟩ := onto _ hx
    obtain ⟨j,b,rfl⟩ := onto _ hy
    rw [r _ _ a b,r _ _ b a]
    by_cases ne : i = j
    · exact .inl (congrArg (M.app f) ne)
    exact .inr (o.linear _ _ a b ne)
  refine ⟨f,T,c.1,?_,r⟩
  exact (ord_compare ord M.laws.omegaOne_spec.1.1).resolve_left fun l =>
    Rank.uncountable M (ZFCModel.trans (sub_bound l) (sym_bound ⟨_,c.1,inj,onto⟩))

end IU13B1.VisibleOrder
