import RelayIndexRead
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

theorem mountedPanel.encode {a : Plate V} {r : GraphReader V}
    (h : signedPanel V pulseQueries π S P L (refArgs V r π z) a)
    (w : alphabet V J S) (pt : pointsTo V π S J a n)
    (b : mountedPanel V φ l pulseQueries S J P L (refArgs V r π z) π z x y β)
    (g : Grid V π) (m : V.mem z (C V)) (v : V.mem x (C V)) (u : V.mem y (C V)) :
    mountedDigits V φ l pulseQueries a n π z x y β := by
  obtain ⟨U,Y,Q,R,B,q,s,size,j,i,p,f,y',agr,w',vote⟩ := b
  have ω := j.pair.sub _ j.omega
  obtain ⟨d,r',e⟩ := make_diagram g j.pair.extension size ω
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
  obtain ⟨j',hit,mj,ej⟩ := pt.write g w.transitive e k y'
  refine ⟨_,_,_,_,_,_,_,_,q₀,_,z'.1,z'.2,(k.2 _).mpr ⟨n₀,p₀⟩,(e.bit _ _ n₀ o.filter).mpr p,?_ ,
    h.write g w.transitive e k (ne _ o.carrier) (ne _ o.order) ok y' (by rw [eq]; exact agr),
    w'.digits e o.column k j.pair.ground b₃ b₂,j',hit,?_⟩
  · apply everyReading.digits e o.column k
    rw [eq,b₂]
    exact f
  apply (e.deck_iff k j.pair.ground o.column g b₃ b₂ (y₀ 0) ((id' 0).trans (agr.blank w)) mj
    o.carrier o.order (y₀ 4) (y₀ 21) (y₀ 22)).mpr
  rw [ej,id',i,id',id']
  exact vote

end IU13B2.Dyadic.InternalTree.Loom
