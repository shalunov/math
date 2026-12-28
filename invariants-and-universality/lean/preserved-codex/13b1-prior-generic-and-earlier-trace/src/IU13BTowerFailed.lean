import IU13BTowerDrop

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


theorem drop (l : Levels M i d π ρ κ P T E)
    (a : Sequence M F d π ρ κ μ P S i ν) (m₀ : M.Map d F M.omega)
    (o : M.Ordinal κ) (u₀ : Ultra M κ μ)
    (p : M.Product F κ P) (h₀ : Accept M F d π ρ x κ μ)
    (no : ¬∃ f, M.Map f F κ ∧ Diagram M d π ρ F f) : Drops M κ P T i ν := by
  have bad : ¬∃ b, Branch M T E b := fun ⟨_,c⟩ => no (l.realized c a m₀)
  obtain ⟨θ,f,t,v₀⟩ := ordinal_ranking M T E bad
  obtain ⟨j,k,c⟩ := a.row_list o u₀ m₀ p h₀
  refine ⟨θ,f,j,t,v₀.1,k,fun n b => (c _ b).1,?_⟩
  intro n b h g e y z r
  have b' := M.laws.infinity.1.2 _ b
  have l' := (c _ b').2 _ y r
  have d' := (l'.data a m₀ b').2.sub (a.next b) y e z
  have k' : Face M i d π ρ κ n h :=
    ⟨_,(a.1.2 _ b).2,e,(reads m₀ ((M.laws.power_spec _ _).mp (a.1.2 _ b).1) e).mpr d'⟩
  have s := a.typed p l.1 b e
  have u := a.typed p l.1 b' y
  exact v₀.2 _ _ s u ((l.2.2 _ _ s u).mpr ⟨_,_,_,_,rfl,rfl,rfl,k',l',z⟩)

end IU13B1.Towers
