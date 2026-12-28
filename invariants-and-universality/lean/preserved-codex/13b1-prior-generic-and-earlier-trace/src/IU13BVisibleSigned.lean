import IU13BVisibleTogether

namespace IU13B1.VisibleOrder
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

open IU13B.ModelBT.Wadge.Projective.Candidate
variable {c m q' s' t' n' x' a' b' : M.obj}
open IU13B1.RankClock
variable {P₀ ρ₀ ρ₁ ρ₂ G : M.obj}


theorem Runner.project (a₀ : Runner M F d W κ μ T P D η L R p H U V g G π)
    (hx : real M x) (he : real M e) (hu : real M u) (hv : real M v)
    (su : M.sub u e) (sv : M.sub v e)
    (mh : M.Map h T (M.power D)) (ev : ∀ z, M.mem z T → M.atPair η z (M.app h z)) :
    Accepted M κ F d k r s D L R p H U V h x e u v ↔
      Projected M κ μ T G π F d k r s D L R p H U V h x e u v := by
  have aux {i a b q w₀ l} (bw : BadTree M F d k i a b q w₀) (fl : Falling M F d w₀ κ l) :
      M.mem w₀ W := (a₀.wf _).mpr ⟨bw.1,bad_tree_valid a₀.md a₀.inj bw,fl.no_branch a₀.words⟩
  constructor
  · rintro ⟨_,_,c'⟩
    obtain ⟨a,y,f,ma,my,mf,t,c⟩ := recovers c'
    have fr := Wadge.schedule.frequent he ((schedule_reads_iff he hu hv ma my mf).mpr t).1
    rcases c with ⟨z,mz,q₀,q,mq,w₀,l,bw,fl⟩|⟨j,⟨a',fg⟩,q,mq,w₀,l,bw,fl⟩
    · obtain ⟨b,b',r',_⟩ := a₀.together he su sv fr mh ev (aux bw fl) (aux bw fl) x
      exact ⟨b,b',a,y,f,ma,my,mf,t,.inl ⟨z,mz,q₀,q,mq,w₀,bw,r'⟩⟩
    have mem := (a₀.wf _).mpr ⟨hx,j,fg.no_branch a₀.words⟩
    obtain ⟨b,b',r',s'⟩ := a₀.together he su sv fr mh ev mem (aux bw fl) x
    exact ⟨b,b',a,y,f,ma,my,mf,t,.inr ⟨j,r',q,mq,w₀,bw,s'⟩⟩
  rintro ⟨b,b',a,y,f,ma,my,mf,t,c⟩
  have forget {i} (l : Enacted M F d π κ μ T G b e u v i) : Carried M F d κ b i := by
    obtain ⟨_,f',k',_,s'⟩ := l
    exact ⟨f',k',s'⟩
  refine ⟨b,b',a,y,f,ma,my,mf,t,?_⟩
  rcases c with ⟨z,mz,q₀,q,mq,w₀,bw,l⟩|⟨j,n',q,mq,w₀,bw,l⟩
  · exact .inl ⟨z,mz,q₀,q,mq,w₀,bw,forget l⟩
  exact .inr ⟨j,forget n',q,mq,w₀,bw,forget l⟩

end IU13B1.VisibleOrder
