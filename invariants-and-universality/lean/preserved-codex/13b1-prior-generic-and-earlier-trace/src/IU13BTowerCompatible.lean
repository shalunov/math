import IU13BTowerUltra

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


def Projects (M : ZFCModel.{0}) (κ P i ν : M.obj) :=
  ∀ n m, M.mem n M.omega → M.mem m M.omega → M.sub n m →
    ∀ R D, M.sub R (M.power P) → M.sub D (M.power P) →
      (∀ g h, M.Map g (M.app i n) κ → M.Map h (M.app i m) κ → M.sub g h →
        (M.mem g R ↔ M.mem h D)) → (M.mem R (M.app ν n) ↔ M.mem D (M.app ν m))

theorem Sequence.samples (a : Sequence M F d π ρ κ μ P S i ν)
    (q : Accept M F d π ρ x κ μ) (b : M.mem n M.omega) :
    ∃ f, M.Map f (M.app i n) κ ∧ Diagram M d π ρ (M.app i n) f := by
  obtain ⟨_,_,p,_,r⟩ := demands a.1 κ d x
  obtain ⟨f,y,l,_⟩ := q _ b _ (a.2.2 _ b).1 _ _ p (r _ b)
  exact ⟨f,y,l⟩

theorem Sequence.shows (a : Sequence M F d π ρ κ μ P S i ν)
    (m₀ : M.Map d F M.omega) (di : M.InjOn d F)
    (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (l : Normal M κ μ) (w₀ : M.mem M.omega κ)
    (b : M.mem n M.omega) (j₀ : M.Map f (M.app i n) κ) (h : Diagram M d π ρ (M.app i n) f) :
    Shows M κ μ (M.app i n) P f (M.app ν n) := by
  intro R
  rw [(a.2.2 _ b).2 R,row_iff o u₀ l w₀ j₀ h (bound (a.2.2 _ b).1 m₀ di) b]

theorem Sequence.projects (a : Sequence M F d π ρ κ μ P S i ν)
    (m₀ : M.Map d F M.omega) (di : M.InjOn d F)
    (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (l : Normal M κ μ) (w₀ : M.mem M.omega κ)
    (q : Accept M F d π ρ x κ μ) : Projects M κ P i ν := by
  intro n m hn hm s₁ R D r e h
  obtain ⟨f,y,t⟩ := a.samples q hm
  have sub : M.sub (M.app i n) (M.app i m) := by
    intro x hx
    obtain ⟨c,_,k,z⟩ := ((a.2.2 _ hn).1 _).mp hx
    exact ((a.2.2 _ hm).1 _).mpr ⟨c,_,k,s₁ _ z⟩
  obtain ⟨g,k,z⟩ := Wadge.restrict_map y sub
  rw [a.shows m₀ di o u₀ l w₀ hn k (t.sub sub y k z) R,a.shows m₀ di o u₀ l w₀ hm y t D,
    coherent u₀ k y z h]
  exact and_congr (iff_of_true ((M.laws.power_spec _ _).mpr r) ((M.laws.power_spec _ _).mpr e)) Iff.rfl

end IU13B1.Towers
