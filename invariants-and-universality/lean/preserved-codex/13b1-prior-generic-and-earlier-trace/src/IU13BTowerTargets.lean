import IU13BTowerConcentrate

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


theorem Sequence.row_list (a : Sequence M F d π ρ κ μ P S i ν)
    (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (m₀ : M.Map d F M.omega)
    (p : M.Product F κ P) (h : Accept M F d π ρ x κ μ) :
    ∃ j, M.Map j M.omega (M.power (M.power P)) ∧ ∀ n, M.mem n M.omega →
      M.mem (M.app j n) (M.app ν n) ∧ ∀ g, M.Map g (M.app i n) κ → M.mem g (M.app j n) →
        Face M i d π ρ κ n g := by
  obtain ⟨_,r⟩ := M.relate M.omega (M.power (M.power P))
    (push ν (push i (push d (push π (push ρ (M.env κ))))))
    (fun s => ∃ V A, M.atPair (s 2) (s 0) V ∧ M.mem (s 1) V ∧ M.atPair (s 3) (s 0) A ∧
      ∀ g, M.Map g A (s 7) → M.mem g (s 1) →
        Face M (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) g)
    (by unfold Face Reads Bit Address; sets16410)
  change M.Rel _ _ _ (fun n R => ∃ V A, M.atPair ν n V ∧ M.mem R V ∧ M.atPair i n A ∧
      ∀ g, M.Map g A κ → M.mem g R → Face M i d π ρ κ n g) at r
  obtain ⟨j,q,y⟩ := select r (by
    intro n hn
    obtain ⟨R,v₀,l⟩ := a.focus o u₀ m₀ p h hn
    exact ⟨_,(((a.2.2 _ hn).2 _).mp v₀).1,_,_,(a.2.1.2 _ hn).2,v₀,(a.1.2 _ hn).2,l⟩)
  refine ⟨j,q,?_⟩
  intro n hn
  obtain ⟨_,_,t,k,l,z⟩ := y _ hn
  rw [map_at a.1 l,map_at a.2.1 t]
  exact ⟨k,z⟩

end IU13B1.Towers
