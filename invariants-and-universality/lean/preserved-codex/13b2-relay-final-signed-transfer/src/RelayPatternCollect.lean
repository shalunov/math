import RelayPatternWiden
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

theorem alphabet.store (a : alphabet V J S)
    (params : List V.obj) (u : ∀ x ∈ params, V.sub x S) :
    ∃ S', alphabet V J S' ∧ V.sub S S' ∧ ∀ x ∈ params, V.mem x S' := by
  induction params with
  | nil => exact ⟨S,a,fun _ t => t,fun _ t => (List.not_mem_nil t).elim⟩
  | cons x l ih =>
    obtain ⟨T,b,i,m⟩ := ih (fun _ z => u _ (List.mem_cons_of_mem _ z))
    obtain ⟨R,c,k,w⟩ := b.enlarge (Cross.single_count V x) (by
      intro y z
      have e : y = x := (V.laws.pair_spec _ _ _).mp z |>.elim id id
      subst y
      exact fun _ j => i _ (u x List.mem_cons_self _ j))
    refine ⟨R,c,fun _ n => k _ (i _ n),?_⟩
    intro y h
    rcases List.mem_cons.mp h with rfl|s
    · exact w _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
    exact k _ (m _ s)

def roundedShape (V : ZFCModel.{0}) (B f S : V.obj) :=
  V.sub B S ∧ ∀ x, V.mem x f → ∃ y n, V.mem y S ∧ V.mem n V.omega ∧ x = V.ordered y n

theorem alphabet.rounded (a : alphabet V J S) (m : Numbering V B f) :
    ∃ S', alphabet V J S' ∧ V.sub S S' ∧ roundedShape V B f S' := by
  obtain ⟨_,b,i,j⟩ := a.ordered
  obtain ⟨_,c,k,w⟩ := b.ordered
  obtain ⟨S',d,l,y⟩ := c.ordered
  have sub (x) (n : V.mem x S) := l _ (k _ (i x n))
  have digit (n) (p : V.mem n V.omega) := a.transitive _ a.omega _ p
  have h : V.sub B S' := by
    intro z t
    obtain ⟨p,q,u,v,rfl,p',q',u',v'⟩ := (m.1 _).mp t
    exact y _ _ (k _ (i _ (digit p p'))) (w _ _ (i _ (digit q q'))
      (j _ _ (a.words _ q' _ u') (a.words _ p' _ v')))
  refine ⟨_,d,sub,h,fun x n => ?_⟩
  obtain ⟨z,t,e⟩ := m.2.1.1 _ n
  exact ⟨z,_,h _ t,(m.2.1.2 _ t).1,e⟩

end IU13B2.Dyadic.InternalTree.Loom
