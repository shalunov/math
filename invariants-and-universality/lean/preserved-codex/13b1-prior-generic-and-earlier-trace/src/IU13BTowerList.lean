import IU13BTowerGather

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


def Sequence (M : ZFCModel.{0}) (F d π ρ κ μ P S i ν : M.obj) :=
  M.Map i M.omega (M.power F) ∧ M.Map ν M.omega S ∧
    ∀ n, M.mem n M.omega → Slice M F d n (M.app i n) ∧
      ∀ R, M.mem R (M.app ν n) ↔ M.mem R (M.power (M.power P)) ∧
        Row M κ μ d π ρ (M.app i n) R

theorem series (a : Dictionary M F d κ μ P S)
    (m : M.Map d F M.omega) (j₀ : M.InjOn d F) (t : M.Onto d F M.omega)
    (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (l : Normal M κ μ)
    (w₀ : M.mem M.omega κ) (h : Accept M F d π ρ x κ μ) (p : M.Product F κ P) :
    ∃ i ν, Sequence M F d π ρ κ μ P S i ν := by
  obtain ⟨i,im,y⟩ := slices M F d
  obtain ⟨P',z,p',_,b⟩ := demands im κ d x
  obtain rfl : P' = P := M.laws.ext _ _ fun _ => (p' _).trans (p _).symm
  obtain ⟨_,r⟩ := M.relate M.omega S
    (push i (push d (push π (push ρ (push κ (push μ (M.env (M.power (M.power P')))))))))
    (fun e => ∃ A, M.atPair (e 2) (e 0) A ∧ ∃ f, M.Map f A (e 6) ∧
      Reads M (e 3) (e 4) (e 5) A f ∧
        ∀ R, M.mem R (e 1) ↔ M.mem R (e 8) ∧ Big M (e 6) (e 7) A f R)
    (by unfold Reads Bit Address Big Rising Change; sets16410)
  change M.Rel _ _ _ (fun n U => ∃ A, M.atPair i n A ∧ ∃ f, M.Map f A κ ∧
      Reads M d π ρ A f ∧ Shows M κ μ A P' f U) at r
  obtain ⟨ν,v,e⟩ := select r (by
    intro n hn
    obtain ⟨f,k,b₁,_⟩ := h n hn _ (y _ hn) _ _ p' (b _ hn)
    obtain ⟨U,c,j⟩ := a.get m j₀ t o u₀ l w₀ (y _ hn) hn k b₁
    exact ⟨U,c,_,(im.2 _ hn).2,f,k,(reads m (fun _ t₁ => ((y _ hn _).mp t₁).1) k).mpr b₁,j⟩)
  refine ⟨i,ν,im,v,?_⟩
  intro n hn
  obtain ⟨_,z₀,f,k,b₁,t₁⟩ := e _ hn
  obtain rfl := map_at im z₀
  refine ⟨y _ hn,?_⟩
  intro R
  have r₀ := (reads m (fun _ t₂ => ((y _ hn _).mp t₂).1) k).mp b₁
  rw [t₁ R,row_iff o u₀ l w₀ k r₀ (bound (y _ hn) m j₀) hn]

end IU13B1.Towers
