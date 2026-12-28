import IU13BTowerSystems

namespace IU13B1.Towers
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


/-- Internally indexed intersections. Every member contains a typed
assignment and even the whole family is coded on one fixed carrier. -/
structure MeasureOn (M : ZFCModel.{0}) (κ A P U : M.obj) : Prop where
  subsets : ∀ R, M.mem R U → M.sub R (M.power P)
  full : M.mem (M.power P) U
  support : ∀ R, M.mem R U → ∃ y, M.Map y A κ ∧ M.mem y R
  choice : ∀ R S, M.sub R (M.power P) → complement M (M.power P) R S → M.mem R U ∨ M.mem S U
  closed : ∀ R S T, M.mem R U → M.mem S U → M.sub T (M.power P) →
    (∀ y, M.Map y A κ → M.mem y R → M.mem y S → M.mem y T) → M.mem T U
  all : ∀ β j, M.mem β κ → M.Map j β U →
    ∃ R, M.mem R U ∧ ∀ y, M.mem y R ↔ M.mem y (M.power P) ∧
      ∀ n, M.mem n β → M.mem y (M.app j n)

theorem graph_member (q : M.Product F κ P) (s₁ : M.sub A F) (e : M.Map g A κ) :
    M.mem g (M.power P) := by
  apply (M.laws.power_spec _ _).mpr
  intro y hy
  obtain ⟨x,hx,rfl⟩ := e.1 _ hy
  exact (q _).mpr ⟨_,_,s₁ _ hx,(e.2 _ hx).1,rfl⟩

theorem Shows.all (c : Shows M κ μ A P f U) (p : M.Product F κ P)
    (s₁ : M.sub A F) (u₀ : Ultra M κ μ) (h : M.mem β κ) (e : M.Map j β U) :
    ∃ R, M.mem R U ∧ ∀ y, M.mem y R ↔ M.mem y (M.power P) ∧
      ∀ n, M.mem n β → M.mem y (M.app j n) := by
  obtain ⟨R,t⟩ := M.cut (M.power P) (push β (M.env j))
    (fun s => ∀ n, M.mem n (s 1) → ∀ A, M.atPair (s 2) n A → M.mem (s 0) A)
    (by int16410)
  have k (y) : M.mem y R ↔ M.mem y (M.power P) ∧ ∀ n, M.mem n β → M.mem y (M.app j n) := by
    rw [t y]
    exact and_congr_right fun _ =>
      ⟨fun a₀ _ b₀ => a₀ _ b₀ _ (e.2 _ b₀).2,
        fun a₀ _ b₀ _ v₀ => map_at e v₀ ▸ a₀ _ b₀⟩
  obtain ⟨X,v₀,z⟩ := collect u₀ h e fun n b₀ => ((c _).mp (e.2 _ b₀).1).2
  refine ⟨R,(c _).mpr ⟨(M.laws.power_spec _ _).mpr (fun _ b₀ => ((k _).mp b₀).1),X,v₀,?_⟩,k⟩
  exact fun _ _ y t₀ j₀ => (k _).mpr ⟨graph_member p s₁ t₀,fun n b₀ => z n b₀ _ _ y t₀ j₀⟩

end IU13B1.Towers
