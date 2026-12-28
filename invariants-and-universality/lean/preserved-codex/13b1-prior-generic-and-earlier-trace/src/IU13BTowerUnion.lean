import IU13BTowerCofinal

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
    (v₁ : Sequence M F d π ρ κ μ P S i ν) (m₀ : M.Map d F M.omega)
include l c v₁ m₀

theorem Levels.realized : ∃ f, M.Map f F κ ∧ Diagram M d π ρ F f := by
  obtain ⟨_,r⟩ := M.relate F κ (push b (M.env M.omega))
    (fun s => ∃ a t n g, M.mem a (s 3) ∧ M.atPair (s 2) a t ∧ t = M.ordered n g ∧
       M.atPair g (s 0) (s 1)) (by int16410)
  change M.Rel _ _ _ (fun x y => ∃ a t n g, M.mem a M.omega ∧ M.atPair b a t ∧
     t = M.ordered n g ∧ M.atPair g x y) at r
  have ok (a n g) (ha : M.mem a M.omega) (e : M.app b a = M.ordered n g) :=
    (l.here c ha e).2.data v₁ m₀ (l.here c ha e).1
  obtain ⟨f,h,j₀⟩ := select r (by
    intro x hx
    obtain ⟨a,n,g,ha,e,k,_⟩ := l.cover c v₁ m₀ hx hx
    obtain ⟨y,z⟩ := (ok _ _ _ ha e).1.2 _ k
    exact ⟨_,y,_,_,_,_,ha,(c.1.2 _ ha).2,e,z⟩)
  have same (a n g) (ha : M.mem a M.omega) (e : M.app b a = M.ordered n g)
      (x) (hx : M.mem x F) (k : M.mem x (M.app i n)) : M.app f x = M.app g x := by
    obtain ⟨t,_,j,r₀,u₀,h₀,rfl,x₀⟩ := j₀ _ hx
    have p := map_at c.1 h₀
    rcases M.omega_ord.2.2 _ _ ha u₀ with rfl|y|y
    · obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (p.symm.trans e)
      exact (map_at (ok _ _ _ ha e).1 x₀).symm
    · have k₁ := (ok _ _ _ u₀ p).1
      exact (map_at k₁ x₀).symm.trans (map_at k₁ (l.later c u₀ y e p _ ((ok _ _ _ ha e).1.2 _ k).2))
    exact (map_at (ok _ _ _ ha e).1 (l.later c ha y p e _ x₀)).symm
  refine ⟨f,h,?_⟩
  intro x y hx hy
  obtain ⟨a,n,g,ha,e,k,t⟩ := l.cover c v₁ m₀ hx hy
  rw [same _ _ _ ha e _ hx k,same _ _ _ ha e _ hy t]
  exact (ok _ _ _ ha e).2 _ _ k t

end IU13B1.Towers
