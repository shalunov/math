import RelayShelfRequests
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

theorem robustDigits.decode {a : Plate V} (h : signedPanel V forms π S P L r₀ a)
    (t : V.isTrans S) (b : robustDigits V φ l forms a π z x y β)
    (g : Grid V π) (m : V.mem z (C V)) (v : V.mem x (C V)) (u : V.mem y (C V)) :
    robustPanel V φ l forms S P L r₀ π z x y β := by
  obtain ⟨r',D,Q,R,B,c,H,i,q,s,p,j,w,f,o,match',u₀⟩ := b
  obtain ⟨U,Y,d,z',k,e⟩ := p.diagram.read
  have n := (V.laws.power_spec _ _).mp p.diagram.column.1
  have ω := (z'.omega_iff p.chart (n _ p.omega)).mp p.natural
  obtain ⟨x₀,y₀⟩ := (pairedWindow p.diagram z' k e g p.chart p.omega ω p.enters m v u).mp ⟨p,j⟩
  have l₀ := o.read z' g k x₀.omega p.diagram.carrier p.diagram.order w p.omega p.enters
  rw [ω] at l₀
  obtain ⟨e₁,e₂⟩ := h.read t z' k (n _ p.diagram.carrier) (n _ p.diagram.order) (fun i => n _ (p.enters i)) match'
  exact ⟨U,Y,_,_,_,_,_,size_of_range z'.list z'.onto,x₀,y₀,(z'.bit _ _ (n _ w) p.diagram.filter).mp f,
    l₀,e₁,e₂,
    u₀.ready z' k e.ground (ZFCModel.trans (sub_bound k.1) (size_of_range z'.list z'.onto)) g p.omega ω⟩

theorem robustPanel.encode {a : Plate V} (h : signedPanel V forms π S P L r₀ a)
    (t : V.isTrans S) (b : robustPanel V φ l forms S P L r₀ π z x y β)
    (g : Grid V π) (m : V.mem z (C V)) (v : V.mem x (C V)) (u : V.mem y (C V)) :
    robustDigits V φ l forms a π z x y β := by
  obtain ⟨U,Y,Q,R,B,q,s,n,j,i,p,f,y',w,w'⟩ := b
  have ω := j.pair.sub _ j.omega
  obtain ⟨d,r,e⟩ := make_diagram g j.pair.extension n ω
  obtain ⟨D,Q₀,R₀,F,c,o,k,rfl,rfl,rfl⟩ := j.pair.write g e
  obtain ⟨H,x₀⟩ := e.all_numbers g ω
  obtain ⟨b₀,b₁,b₂⟩ := e.onto _ ω
  have b₃ := (k.2 _).mpr ⟨b₁,by rw [b₂]; exact j.omega⟩
  have p₀ := (j.pair.generic.inside q p).1
  obtain ⟨q₀,n₀,rfl⟩ := e.onto _ (j.pair.sub _ p₀)
  have old (a : Fin 24) : V.mem (s a) U := by
    have z₀ := j.enters a.val
    simpa only [readWindow,dite_eq_left a.isLt] using z₀
  choose slots ok id' using fun a => e.onto _ (j.pair.sub _ (old a))
  have eq : V.app d ∘ slots = s := funext id'
  have y₀ (a) := (k.2 _).mpr ⟨ok a,by rw [id']; exact old a⟩
  have z' := (pairedWindow (l := decidingLaws l) (β := β) o e k j.pair g x₀ b₃ b₂ y₀ m v u).mpr
    (by rw [eq]; exact ⟨j,i⟩)
  have ne := (V.laws.power_spec _ _).mp o.column.1
  refine ⟨_,_,_,_,_,_,_,_,q₀,_,z'.1,z'.2,(k.2 _).mpr ⟨n₀,p₀⟩,(e.bit _ _ n₀ o.filter).mpr p,?_ ,
    h.write g t e k (ne _ o.carrier) (ne _ o.order) ok y' (by rw [eq]; exact w),
    w'.digits e o.column k j.pair.ground b₃ b₂⟩
  apply everyReading.digits e o.column k
  rw [eq,b₂]
  exact f

end IU13B2.Dyadic.InternalTree.Loom
