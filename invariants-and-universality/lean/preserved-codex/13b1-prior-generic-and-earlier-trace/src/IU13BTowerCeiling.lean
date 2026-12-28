import IU13BTowerSolovay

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


def HasHeight (M : ZFCModel.{0}) (T E β : M.obj) :=
  M.Ordinal β ∧ ∃ f, M.Map f T β ∧ ∀ x y a b, M.mem x T → M.mem y T →
    M.atPair E x y → M.atPair f x a → M.atPair f y b → M.mem b a

def Ceiling (M : ZFCModel.{0}) (T θ : M.obj) :=
  M.Ordinal θ ∧ ∀ E, (∀ z, M.mem z E → ∃ x y, M.mem x T ∧ M.mem y T ∧ z = M.ordered x y) →
    (¬∃ b, Branch M T E b) → ∃ f, IU13B2.Dyadic.InternalTree.Rank M T E θ f

theorem ceiling (M : ZFCModel.{0}) (T : M.obj) : ∃ θ, Ceiling M T θ := by
  obtain ⟨P,p⟩ := M.cartesian T T
  have d₁ : InternallyCodedRelation M (fun s => HasHeight M (s 0)) := by
    intro ι i j
    unfold HasHeight
    apply D.both (dRankOrdinal M j)
    sets16410
  obtain ⟨W,r⟩ := ground_internal_witness_bound (ground_transitive_cover M) d₁ (M.env T) (M.power P)
  obtain ⟨B,k⟩ := M.cut W (M.env T) _ (dRankOrdinal M 0)
  change ∀ y, M.mem y B ↔ M.mem y W ∧ M.Ordinal y at k
  refine ⟨_,sup_ord (M := M) (x := B) (fun _ b => ((k _).mp b).2),?_⟩
  intro E h z
  have q := (M.laws.power_spec P E).mpr (fun _ hx => (p _).mpr (h _ hx))
  obtain ⟨β,f,o,w₀⟩ := ordinal_ranking M T E z
  obtain ⟨α,l,o₀,g,e,c⟩ := r _ q ⟨β,o,f,w₀.1,by
    intro x y a b hx hy xy xa yb
    rw [←map_at w₀.1 xa,←map_at w₀.1 yb]
    exact w₀.2 _ _ hx hy xy⟩
  have u₀ : M.sub α (M.sUnion B) := fun _ t => (M.laws.union_spec _ _).mpr
    ⟨_,(k _).mpr ⟨l,o₀⟩,t⟩
  exact ⟨g,widen e u₀,fun _ _ hx hy xy => c _ _ _ _ hx hy xy (e.2 _ hx).2 (e.2 _ hy).2⟩

end IU13B1.Towers
