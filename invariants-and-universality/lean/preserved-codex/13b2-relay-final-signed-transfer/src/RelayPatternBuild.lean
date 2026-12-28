import RelayPatternScore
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

def signedPanel (V : ZFCModel.{0}) (l : List Formula) (π S P L : V.obj)
    (s : Nat → V.obj) (a : Plate V) :=
  V.mem a.r (C V) ∧ V.mem a.D (C V) ∧ V.mem a.p V.omega ∧ V.mem a.l V.omega ∧
    (∀ i, V.mem (a.s i) V.omega) ∧
    ∃ U d, Diagram V π U d a.r ∧ inColumn V d U S a.D ∧
      agreesOn V l S U P L (V.app d a.p) (V.app d a.l) s (readWindow (V.app d ∘ a.s))

theorem build_panel {s : Fin 24 → V.obj} (g : Grid V π)
    (l : List Formula) (w : alphabet V J S) (P L : V.obj) :
    ∃ a, signedPanel V l π S P L (readWindow s) a := by
  obtain ⟨X,A,U,f,h,z,m⟩ := internal_hull l w.small (P :: L :: List.ofFn s)
  have c := h.c
  have t := h.covers w.transitive z
  have u := ZFCModel.trans (size_of_range c.maps.1 c.maps.2) c.hull.count
  obtain ⟨d,r,b⟩ := make_diagram g c.transitive u (t _ w.omega)
  obtain ⟨D,v,k⟩ := b.column t
  have p := m P List.mem_cons_self
  have q := m L (List.mem_cons_of_mem _ List.mem_cons_self)
  have i (j) := m (s j) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_ofFn.mpr ⟨j,rfl⟩)))
  obtain ⟨p',p₀,x⟩ := b.onto _ (c.maps.1.2 _ p).1
  obtain ⟨q',q₀,y⟩ := b.onto _ (c.maps.1.2 _ q).1
  choose s' o e using fun j => b.onto _ (c.maps.1.2 _ (i j)).1
  have eq : V.app d ∘ s' = V.app f ∘ s := funext e
  refine ⟨⟨r,D,p',q',s'⟩,b.encoding,v,p₀,q₀,o,U,d,b,k,?_⟩
  change agreesOn V l S U P L (V.app d p') (V.app d q') (readWindow s)
    (readWindow (V.app d ∘ s'))
  rw [x,y,eq,window_map]
  exact h.resolves p q (window_valid (J := fun x => V.mem x A) i)
    w.transitive z (fun _ m => m)

end IU13B2.Dyadic.InternalTree.Loom
