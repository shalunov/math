import RelayIntervalOld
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
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem closedTests.at_stage (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {A F : (extension M g).obj} (t : closedTests (extension M g) A)
    (ha : V.mem a V.omegaTwo) (z : ReflectsAt sys M g A F a) : TracedAt sys M g A F a := by
  obtain ⟨Q,c,h,j,u,h₀,v,hc,one,two,B,f,b,w,y⟩ := z
  obtain ⟨R,q⟩ := cut_exists V P (V.succ a)
  obtain ⟨s,_,_,_,_,m⟩ := mount sys ha c q
  obtain ⟨W⟩ := stock_exists (s.world g)
  obtain ⟨p,d⟩ := active_tower s m M g j v W
  obtain ⟨i,k,r,l,H,a₀,o⟩ := realize_factor p d
  obtain ⟨Z,T,x,r₀,q,n⟩ := closedTests.old (e := j) (factor_first p) i k t o b
  exact ⟨_,_,s,_,_,_,_,m,j,u,v,hc,one,two,B,f,b,w,y,W,p,d,i,k,r,l,H,Z,T,a₀,o,
    zero_rule (factor_first p) i k o,x,r₀,q,n⟩

theorem closedTests.project [Countable V.obj] (sys : System V P L T D₀ φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {A : (extension M g).obj} (t : closedTests (extension M g) A) (h : vertical (extension M g) A) :
    mountedSigns (extension M g) A := by
  obtain ⟨W⟩ := stock_exists V
  obtain ⟨π,_,d,_⟩ := book_exists W
  obtain ⟨F,l⟩ := section_list (grid_up d (checkInclusion M g)) h
  obtain ⟨B,b,_,k⟩ := reflect_club sys hc M g A F l.1 (IU13B1.Reflection.whole V)
  obtain ⟨R,Y,D,j⟩ := actual_rows sys M g
  obtain ⟨a,m,u,x,y⟩ := j.choose_stage hc d b A
  have z := closedTests.at_stage sys M g t (b.sub _ m) (k a m u)
  have e := both_at sys M g d l (capture_at sys M g z)
  have p := residual_stage sys M g (stage_data sys M g e)
  exact j.finish_stage hc d (stage_probe sys M g (shorter_stage sys hc M g p)) x y

end IU13B2.Dyadic.InternalTree.Loom
