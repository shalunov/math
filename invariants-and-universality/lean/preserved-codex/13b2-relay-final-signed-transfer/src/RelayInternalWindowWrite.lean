import RelayInternalWindowRead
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

theorem sectionProbe.write (a : sectionProbe V l π z x y β) (g : Grid V π)
    (m : V.mem z (C V)) (v : V.mem x (C V)) (w : V.mem y (C V)) :
    numericProbe V l π z x y β := by
  obtain ⟨U,Y,P,L,B,s,h,t,b⟩ := a
  have ω := t.pair.sub _ t.omega
  obtain ⟨d,r,e⟩ := make_diagram g t.pair.extension h ω
  obtain ⟨D,p,l',F,c,j,k,rfl,rfl,rfl⟩ := t.pair.write g e
  obtain ⟨H,q⟩ := e.all_numbers g ω
  obtain ⟨i,o,f⟩ := e.onto _ ω
  have old (i : Fin 24) : V.mem (s i) U := by
    have u := t.enters i.val
    simpa only [readWindow,dite_eq_left i.isLt] using u
  choose a u₀ z₀ using fun i => e.onto _ (t.pair.sub _ (old i))
  have eq : V.app d ∘ a = s := funext z₀
  have eq' := (window_map (V.app d) a).symm.trans (congrArg readWindow eq)
  have i₀ := window_valid (s := a) (J := fun x => V.mem x V.omega) u₀
  have k₀ := (V.laws.power_spec _ _).mp j.column.1
  refine ⟨r,D,p,l',F,c,H,i,a,⟨j,q,(k.2 _).mpr ⟨o,by rw [f]; exact t.omega⟩,
    (e.omega_iff q o).mpr f,?_,?_,?_,?_,?_,?_⟩,
    (e.grid_read q g (u₀ 4)).mpr ((z₀ 4).trans b)⟩
  · exact fun n => (k.2 _).mpr ⟨u₀ n,by rw [z₀]; exact old n⟩
  · exact (e.real_iff q m (u₀ 5)).mpr ((z₀ 5).trans t.zed)
  · exact (e.real_iff q v (u₀ 6)).mpr ((z₀ 6).trans t.input)
  · exact (e.real_iff q w (u₀ 7)).mpr ((z₀ 7).trans t.output)
  · intro φ n
    apply (e.sat k φ _ (slot_indices (k₀ _ j.carrier) (k₀ _ j.order) i₀)).mpr
    rw [compose_pair,eq']
    exact t.axioms _ n
  apply (e.sat e.all _ _ (slot_indices j.filter o i₀)).mpr
  rw [compose_pair,f,eq']
  exact t.accepts

theorem exact_numeric_probe (l : List Formula) (g : Grid V π) (m : V.mem z (C V)) (v : V.mem x (C V))
    (w : V.mem y (C V)) (β : Prop) :
    numericProbe V l π z x y β ↔ sectionProbe V l π z x y β :=
  ⟨fun h => h.read g m v w,fun h => h.write g m v w⟩

end IU13B2.Dyadic.InternalTree.Loom
