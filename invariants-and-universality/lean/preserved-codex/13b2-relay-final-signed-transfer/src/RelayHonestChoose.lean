import RelayHonestProbe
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

def catchesBits (V : ZFCModel.{0}) (A : V.obj) :=
  ∀ P L B a n, V.mem P A → V.mem L A → V.mem B A → V.mem a A → V.mem n A →
    (∃ D, V.mem D A ∧ decidesBit V P L B a n D) ∧
    ∀ w, V.mem w A → (∃ p q, deliversBit V P L B a n w p q) →
      ∃ p q, V.mem p A ∧ V.mem q A ∧ deliversBit V P L B a n w p q

theorem needsBits (V : ZFCModel.{0}) : Needs V (catchesBits V) := by
  have x := selection (V := V) (fun s =>
    decidesBit V (s 1) (s 2) (s 3) (s 4) (s 5) (s 0))
    (by unfold decidesBit deliversBit Wire; int16410)
  have y := selection (V := V) (fun s =>
    ∃ q, deliversBit V (s 2) (s 3) (s 4) (s 5) (s 6) (s 1) (s 0) q)
    (by unfold deliversBit Wire; int16410)
  have z := selection (V := V) (fun s =>
    deliversBit V (s 3) (s 4) (s 5) (s 6) (s 7) (s 2) (s 1) (s 0))
    (by unfold deliversBit Wire; int16410)
  apply (x.both (y.both z)).gives
  rintro A ⟨i,j,k⟩ P L B a n r s t u v
  let b := push P (push L (push B (push a (V.env n))))
  have m : ∀ d, V.mem (b d) A :=
    in_push _ (in_push _ (in_push _ (in_push (V.env n) (fun _ => v) u) t) s) r
  refine ⟨i b m (exists_decides V P L B a n),?_⟩
  intro w f g
  obtain ⟨p,p₀,h⟩ := j _ (in_push b m f) g
  obtain ⟨q,q₀,l⟩ := k _ (in_push _ (in_push b m f) p₀) h
  exact ⟨p,q,p₀,q₀,l⟩

def observedBits (V : ZFCModel.{0}) (B : V.obj) (G : Set V.obj) (a n : V.obj) :=
  ∃ p ∈ G, ∃ q ∈ G, Wire V B a n p q

theorem catchesBits.observe (c : catchesBits V A)
    (j : V.mem M.carrier A) (k : V.mem M.edges A)
    (w : V.mem B A) (u : V.mem a A) (v : V.mem n A)
    (g : Generic O G) (h : Reading.Hits V M.carrier M.edges A G) :
    observedBits V B G a n ↔ observedBits V B (Reading.Trace V A G) a n := by
  refine ⟨?_,fun ⟨p,b,q,i,d⟩ => ⟨p,b.2,q,i.2,d⟩⟩
  rintro ⟨p,b,q,i,d⟩
  obtain ⟨⟨D,f,l⟩,o⟩ := c _ _ _ _ _ j k w u v
  obtain ⟨z,e,r,y⟩ := h _ f (l.dense (graph_order M))
  have m := to_meets M g
  obtain ⟨x,x₀,x₁,x₂⟩ := m.directed _ _ b i
  obtain ⟨t,t₀,t₁,t₂⟩ := m.directed _ _ e x₀
  have s := graph_order M
  have a₀ := ((l z).mp y).2.resolve_right (fun j' =>
    j' ⟨t,m.inside _ t₀,t₁,p,q,m.inside _ b,m.inside _ i,
      s.transitive _ _ _ (m.inside _ t₀) (m.inside _ x₀) (m.inside _ b) t₂ x₁,
      s.transitive _ _ _ (m.inside _ t₀) (m.inside _ x₀) (m.inside _ i) t₂ x₂,d⟩)
  obtain ⟨p',q',p₀,q₀,s₀,s₁,w₀,w₁,d'⟩ := o z r a₀
  exact ⟨p',⟨p₀,m.weak _ _ e s₀ w₀⟩,q',⟨q₀,m.weak _ _ e s₁ w₁⟩,d'⟩

end IU13B2.Dyadic.InternalTree.Loom
