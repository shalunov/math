import IU13BRankClockWitness

namespace IU13B1.RankClock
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


variable {F₀ G₀ D₀ H₀ L₀ L N : M.obj}

open IU13B1.Clock IU13B2.Dyadic
variable {i₂ i₃ y₀ y₁ y₂ W₀ W₁ W₂ j₀ j₁ f₁ f₂ φ χ l τ ψ σ θ : M.obj}

def Accepted (M : ZFCModel.{0}) (κ F d k r s D L R p H U V h x e u v : M.obj) :=
  ∃ b, Visit M D L R p H U V h x e u v b ∧
    SignedPlay M F d k r s x e u v (Carried M F d κ b)

theorem recovers (b₀ : SignedPlay M F d k r s x e u v (Carried M F d κ b)) :
    Projection.Replay M κ F d k r s x e u v := by
  obtain ⟨a,y,f,ma,my,mf,t,c⟩ := b₀
  refine ⟨a,y,f,ma,my,mf,t,?_⟩
  rcases c with ⟨z,mz,q₀,q,mq,w₀,bw,l,fl,_⟩|⟨j,⟨g,fg,_⟩,q,mq,w₀,bw,l,fl,_⟩
  · exact .inl ⟨z,mz,q₀,q,mq,w₀,l,bw,fl⟩
  exact .inr ⟨j,⟨g,fg⟩,q,mq,w₀,l,bw,fl⟩

theorem signed (h' : Bundle M κ μ T P D η) (c : M.Card κ) (u₀ : Ultra M κ μ)
    (wk : M.mem M.omega κ) (rt : Root M p)
    (rd : Readouts M D H U V) (ar : Arcs M D L R κ H)
    (he : real M e) (hu : real M u) (hv : real M v) (su : M.sub u e) (sv : M.sub v e)
    (mh : M.Map h T (M.power D)) (events : ∀ z, M.mem z T → M.atPair η z (M.app h z))
    (small : Count M F) :
    Projection.Replay M κ F d k r s x e u v ↔ Accepted M κ F d k r s D L R p H U V h x e u v := by
  constructor
  · rintro ⟨a,y,f,ma,my,mf,t,c'⟩
    have fr := Wadge.schedule.frequent he ((schedule_reads_iff he hu hv ma my mf).mpr t).1
    rcases c' with ⟨z,mz,q₀,q,mq,w₀,l,bw,fl⟩|⟨j,⟨g,fg⟩,q,mq,w₀,l,bw,fl⟩
    · obtain ⟨b,b',r',_⟩ := witness h' c u₀ wk rt rd ar he su sv fr mh events small fl fl x
      exact ⟨b,b',a,y,f,ma,my,mf,t,.inl ⟨z,mz,q₀,q,mq,w₀,bw,r'⟩⟩
    obtain ⟨b,b',r',s'⟩ := witness h' c u₀ wk rt rd ar he su sv fr mh events small fg fl x
    exact ⟨b,b',a,y,f,ma,my,mf,t,.inr ⟨j,r',q,mq,w₀,bw,s'⟩⟩
  rintro ⟨_,_,q⟩
  exact recovers q

end IU13B1.RankClock
