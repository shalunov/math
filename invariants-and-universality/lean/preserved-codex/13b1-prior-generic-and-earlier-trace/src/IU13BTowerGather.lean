import IU13BTowerSpell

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


def Shows (M : ZFCModel.{0}) (κ μ A P f U : M.obj) :=
  ∀ R, M.mem R U ↔ M.mem R (M.power (M.power P)) ∧ Big M κ μ A f R

theorem Dictionary.get (a : Dictionary M F d κ μ P S)
    (m : M.Map d F M.omega) (j₀ : M.InjOn d F) (t : M.Onto d F M.omega)
    (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (l : Normal M κ μ)
    (w₀ : M.mem M.omega κ) (h : Slice M F d n A) (b : M.mem n M.omega)
    (q : M.Map f A κ) (dx : Diagram M d π ρ A f) :
    ∃ U, M.mem U S ∧ Shows M κ μ A P f U := by
  have y := bound h m j₀
  obtain ⟨i,p,hi,mp,_,dp⟩ := numbered o dx q y b
  have p₀ := widen mp (M.omega_ord.1 _ hi)
  have p₁ := widen p₀ (o.1 _ w₀)
  obtain ⟨v,r,z⟩ := spell m j₀ t h b p₀
  obtain ⟨U,c⟩ := M.cut (M.power (M.power P)) (push κ (push μ (push A (M.env p))))
    (fun e => Big M (e 1) (e 2) (e 3) (e 4) (e 0))
    (by unfold Big Rising Change; sets16410)
  change Shows M κ μ A P p U at c
  refine ⟨U,(a.2 U).mpr ⟨v,n,A,p,b,r,h,p₀,z,c⟩,?_⟩
  intro R
  rw [c R,←row_iff o u₀ l w₀ p₁ dp y b,←row_iff o u₀ l w₀ q dx y b]

theorem Shows.unique (a : Shows M κ μ A P f U) (b : Shows M κ μ A P f V) :
    U = V := M.laws.ext _ _ fun _ => (a _).trans (b _).symm

end IU13B1.Towers
