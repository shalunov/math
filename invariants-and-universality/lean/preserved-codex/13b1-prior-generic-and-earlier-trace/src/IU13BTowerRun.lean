import IU13BTowerFaces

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


variable (l : Levels M i d π ρ κ P T E) (c : Branch M T E b)
include l c

theorem Levels.step (hx : M.mem x M.omega) :
    StepAt M i d π ρ κ (M.app b x) (M.app b (M.succ x)) :=
  (l.2.2 _ _ (c.1.2 _ hx).1 (c.1.2 _ (M.laws.infinity.1.2 _ hx)).1).mp (c.2 x hx)

theorem Levels.later (hx : M.mem x M.omega) (hy : M.mem y x)
    (e : M.app b y = M.ordered n f) (r : M.app b x = M.ordered m g) : M.sub f g := by
  let Z := fun a : Nat → M.obj => ∀ y n f m g, M.mem y (a 0) →
    (∃ z, z = M.ordered n f ∧ M.atPair (a 1) y z) → (∃ z, z = M.ordered m g ∧ M.atPair (a 1) (a 0) z) → M.sub f g
  have z : M.D Z := by
    unfold Z
    sets16410
  refine M.induct (M.env b) Z z (fun _ _ _ _ _ v => (M.laws.empty_spec _ v).elim) ?_
    x hx y n f m g hy ⟨_,e,(c.1.2 _ (small hx _ hy)).2⟩ ⟨_,r,(c.1.2 _ hx).2⟩
  rintro a ha p j s u t v ja ⟨_,rfl,hj⟩ ⟨_,rfl,hv⟩
  change M.atPair b j (M.ordered s u) at hj
  change M.atPair b (M.succ a) (M.ordered t v) at hv
  obtain ⟨q,w,_,_,j₀,_,j₁,_,_,k⟩ := l.step c ha
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (j₁.symm.trans (map_at c.1 hv))
  rcases (M.mem_succ _ _).mp ja with j₂|rfl
  · exact down (p _ _ _ _ _ j₂ ⟨_,rfl,hj⟩ ⟨_,j₀,(c.1.2 _ ha).2⟩) k
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (j₀.symm.trans (map_at c.1 hj))
  exact k

end IU13B1.Towers
