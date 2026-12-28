import IU13BClockSplit

namespace IU13B1.Clock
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



theorem front (rb : Rising M b κ X) (t' : M.sub i κ) (hy : M.mem y X)
    (lt : ∀ j, M.mem j κ → M.mem y (M.app b j)) :
    ∃ s, Rising M s i X ∧ (M.mem M.empty i → M.atPair s M.empty y) := by
  classical
  obtain ⟨_,rel⟩ := M.relate i X (push b (push y (M.env M.empty)))
    (fun s => (s 0 = s 4 ∧ s 1 = s 3) ∨ (s 0 ≠ s 4 ∧ M.atPair (s 2) (s 0) (s 1)))
    (by int16410)
  obtain ⟨s,ms,ev⟩ := select rel (by
    intro j hj
    by_cases z' : j = M.empty
    · exact ⟨y,hy,.inl ⟨z',rfl⟩⟩
    exact ⟨_,(rb.1.2 _ (t' _ hj)).1,.inr ⟨z',(rb.1.2 _ (t' _ hj)).2⟩⟩)
  have value (j v) (hv : M.atPair s j v) :
      (j = M.empty ∧ v = y) ∨ (j ≠ M.empty ∧ M.atPair b j v) := by
    rw [← map_at ms hv]
    exact ev _ (pair_domain ms hv).1
  refine ⟨s,⟨ms,?_⟩,?_⟩
  · intro j k v w hv hw jk
    rcases value _ _ hw with ⟨rfl,_⟩|⟨_,l⟩
    · exact (M.laws.empty_spec _ jk).elim
    rcases value _ _ hv with ⟨_,rfl⟩|⟨_,m'⟩
    · rw [←map_at rb.1 l]
      exact lt _ (pair_domain rb.1 l).1
    exact rb.2 _ _ _ _ m' l jk
  intro hi
  have eq : M.app s M.empty = y := ((value _ _ (ms.2 _ hi).2).resolve_right
    (fun v' => v'.1 rfl)).2
  exact eq ▸ (ms.2 _ hi).2

theorem first_mem (hi : M.mem i M.omega) : M.mem M.empty (M.succ i) := by
  rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hi with h'|h'|h'
  · exact (M.mem_succ _ _).mpr (.inr h')
  · exact (M.mem_succ _ _).mpr (.inl h')
  exact (M.laws.empty_spec _ h').elim

end IU13B1.Clock
