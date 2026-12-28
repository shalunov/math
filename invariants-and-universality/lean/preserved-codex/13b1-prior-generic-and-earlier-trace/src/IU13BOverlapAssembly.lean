import IU13BOverlapReject

namespace IU13B1.Overlap
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short

open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}

open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}

variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}


variable {A₀ : Stock V}
variable (w : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable {U₀ ρ₀ : V.obj}

structure Assembly (M : Presentation Ω) (A₀ : Stock V)
    (sys : System V P L T D φ ψ) (Q R a d p τ U₀ ρ₀ : V.obj)
    (H A U f b π s r v X Y Z₀ W t j J q μ R₁ S₁ D₁ K₁ σ : V.obj)
    (l₀ : List Formula) (cut : Cut V P t J) : Prop where
  source : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀
  ready : Rise.Ready V P L A
  root : Reading.Master V R L A q
  valid : V.mem q J
  feed : Feeds (Cross.graph (cut_order sys.iter.orderOn cut)) A₀ Q R A f U₀ ρ₀ μ
  copy : CopyName (Cross.graph (cut_order sys.iter.orderOn cut)) A f b π v μ R₁ S₁ D₁ K₁ σ
  lift : ∀ l, Refines (internalOrder (cut_order sys.iter.orderOn cut)) l q →
    Joins Ω (internalOrder (cut_order sys.iter.orderOn cut)) A₀
      (fun Z F => Pull V U₀ ρ₀ F = Motion.View V U₀ Z) Q R p l

def Across (M : Presentation Ω) (A₀ : Stock V) (sys : System V P L T D φ ψ)
    (a d p τ U₀ ρ₀ : V.obj) (l₀ : List Formula) (params : List V.obj) :=
  ∃ Q R, ∃ s₀ : Cross.Stage V P L T D Q R V.empty, ∃ N E F I, Mounted s₀ N E F I ∧
  ∃ H A U f b π s r v X Y Z₀ W t j J q μ R₁ S₁ D₁ K₁ σ, ∃ cut : Cut V P t J,
    Assembly M A₀ sys Q R a d p τ U₀ ρ₀ H A U f b π s r v X Y Z₀ W t j J q μ R₁ S₁ D₁ K₁ σ
      l₀ cut ∧ (∀ x ∈ params, V.mem x A)

theorem across [Countable V.obj] (sys : System V P L T D φ ψ) (i : V.mem a d) (o : V.Ordinal d)
    (old : Opens Ω A₀ (fun Z F => Pull V U₀ ρ₀ F = Motion.View V U₀ Z) p)
    (live : Insists Ω A₀ (fun Z F => Pull V U₀ ρ₀ F = Motion.View V U₀ Z) p)
    (M : Presentation Ω) (τ : V.obj) (l₀ : List Formula) (params : List V.obj) :
    Across M A₀ sys a d p τ U₀ ρ₀ l₀ params := by
  obtain ⟨Q,c⟩ := cut_exists V P V.empty
  obtain ⟨R,d'⟩ := cut_exists V P (V.succ V.empty)
  have e := V.laws.omegaOne_spec.1.1.1 _ V.laws.omegaOne_spec.2.1 _ V.laws.infinity.1.1
  obtain ⟨s₀,_,_,_,_,m⟩ := mount sys (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ e) c d'
  obtain ⟨H,A,U,f,b,π,s,r,v,X,Y,Z₀,W,t,j,w,ready,list,q,root,all⟩ :=
    first sys s₀ m A₀ i o old live M τ l₀ params
  obtain ⟨J,cut⟩ := cut_exists V P t
  let B' := Cross.graph (cut_order sys.iter.orderOn cut)
  obtain ⟨μ,feed⟩ := encode s₀ m A₀ w.main.collapse B' U₀ ρ₀
  obtain ⟨_,_,_,_,_,copy⟩ := copy_name B' w.main.collapse.maps.1
    w.main.collapse.hull.count b π v μ
  exact ⟨_,_,s₀,_,_,_,_,m,H,A,U,f,b,π,s,r,v,X,Y,Z₀,W,t,j,J,q,μ,_,_,_,_,_,cut,
    ⟨w,ready,root,(all _ cut).1,feed,copy,(all _ cut).2⟩,list⟩

end IU13B1.Overlap
