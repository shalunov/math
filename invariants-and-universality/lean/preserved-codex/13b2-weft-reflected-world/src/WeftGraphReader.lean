import WeftLink
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}

theorem graph_reader [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (c : Cut V P J Q) (j : V.mem J V.omegaOne) (n₀ : V.mem V.empty J)
    (s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (h : TraceCondition M Q₀ R₀ A f τ p) :
    ∃ a q, readsGraph M a Q₀ R₀ p q τ := by
  have j₀ := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ j
  obtain ⟨π,B₀,k,Γ,θ,ζ,B,_,num,hθ,_,w,_,l⟩ := prefix_reading sys c j₀ (below_one j) M
  obtain ⟨_,_,_,A₀,_,_,b,π₀,d,r,v,X,Y,_,_,u,_,_,a,i,_,X₁,Y₁,T₁,S,net,l₀⟩ := l τ [] [p]
  obtain ⟨q,n,m,_,_,⟨K,b₀,o⟩,use⟩ := l₀ _ h.1 (a _ (by simp))
  obtain ⟨j',hj',e⟩ := u.read.full _ (i _ n₀)
  have y : V.atPair b j' V.empty := e ▸ (u.read.domain.2 _ hj').2
  obtain ⟨U,it⟩ := truncation sys.iter c
  have oo := ord_mem V.laws.omegaOne_spec.1.1 j
  obtain ⟨s,_,_,_,_,z⟩ := short_mount sys c s₀.here n₀ oo s₀.left s₀.right it
  have narrow := cut_narrow (prior_signals sys w hθ c (ord_mem V.laws.omegaTwo_spec.1.1 j₀) ζ) net
  let gr : GraphReader V := ⟨π,X₁,Y₁,T₁,S,π₀,d,r,X,Y,v,n,b,B,k,j'⟩
  obtain ⟨w₀,i₀⟩ := playback V π j'
  refine ⟨gr,q,m.2.1,⟨K,b₀,w₀,o,i₀⟩,?_⟩
  intro G g E e'
  obtain ⟨⟨K',b',o'⟩,Z,t',f₀,f₁,_,_,m₀,m₁,m₂⟩ := use g
  obtain ⟨w',i'⟩ := playback E (e'.j π) (e'.j j')
  refine ⟨⟨K',b',w',o',i'⟩,⟨t',m₀,Z,f₀,m₁⟩,?_⟩
  rintro K₂ b₂ v₂ t₂ ⟨o₂,i₂⟩ ⟨h₂,Z₂,c₂,d₂⟩
  obtain rfl := collects_unique f₀ c₂
  have b₁ := lift_map e' u.read.domain
  rw [e'.natural] at b₁
  obtain ⟨d₃,d₄⟩ := tape_congr b₁ (narrow_up narrow e')
    (network_rank it u.read.domain net e') o₂ m₀ h₂ m₁ d₂
  obtain ⟨o₀,o₁,o₃⟩ := m₂ K₂ b₂ o₂
  refine ⟨fun i => d₃.mp (o₀ i),?_,?_⟩
  · intro i
    have p₀ := (o₁.mp (d₃.mpr i)).1
    exact ⟨p₀,(o₃ (d₃.mpr i) (h.2 g p₀).1).trans d₄⟩
  intro x y' x₀ y₀
  exact tape_pass sys c j n₀ s z s₀.left s₀.right M g num y x₀ y₀
    _ _ _ f₀.1 h₂ d₂ i₂ f₁

end IU13B2.Dyadic.InternalTree.Loom
