import IU13BClockGap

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



theorem clock (he : real M e) (fr : frequent M e) :
    ∃ f, M.Map f M.omega M.omega ∧ ∀ i, M.mem i M.omega → ¬M.mem i e →
      M.mem (M.app f (M.succ i)) (M.app f i) := by
  obtain ⟨_,rel⟩ := M.relate M.omega M.omega (push e (M.env M.omega))
    (fun s => ∃ A, (∀ k, M.mem k A ↔ M.mem k (s 3) ∧ Gap M (s 2) (s 0) k) ∧
      M.Equinum A (s 1)) (by unfold Gap; sets16410)
  change M.Rel _ _ _ (fun i n => ∃ A, Wait M e i A ∧ M.Equinum A n) at rel
  obtain ⟨f,mf,p'⟩ := select rel (by
    intro i hi
    obtain ⟨A,wa⟩ := waits M e i
    obtain ⟨n,k',v'⟩ := finite hi he fr wa
    exact ⟨_,k',A,wa,v'⟩)
  refine ⟨_,mf,?_⟩
  intro i hi no
  have si := M.laws.infinity.1.2 _ hi
  obtain ⟨A,wa,eq⟩ := p' _ hi
  obtain ⟨D,wd,f',m',_,o'⟩ := p' _ si
  obtain ⟨ma,sub,mi⟩ := shrinks hi he no wa wd
  have small := small_of_equinum eq
  have n := (mf.2 i hi).1
  have l := (mf.2 _ si).1
  rcases M.pred _ n with eq₀|⟨r',hr,e'⟩
  · rw [eq₀] at small
    obtain ⟨_,t',_⟩ := small
    exact (M.laws.empty_spec _ (t'.2 _ ma).1).elim
  rw [e'] at small ⊢
  have sub' := ZFCModel.trans (size_of_range m' o') (delete_bound small ma sub mi)
  apply (M.mem_succ _ _).mpr
  rcases M.omega_ord.2.2 _ _ l hr with eq'|lo|no'
  · exact .inr eq'
  · exact .inl lo
  exact (smaller (M.finite_card l) no' sub').elim

end IU13B1.Clock
