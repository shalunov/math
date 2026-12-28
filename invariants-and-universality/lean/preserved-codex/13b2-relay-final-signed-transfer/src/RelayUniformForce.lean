import RelayUniformSwitch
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

open IU11121.Hull

theorem SampleExtension.uniform
    (e : SampleExtension M (requestNames V ((needList V [φ]).choose ++ l)) [φ] X A U f B Y G)
    {s : Nat → V.obj} (w : allChecked M r₀ s) (u : ∀ t, V.mem (r₀ t) A) (t : ∀ b, V.mem (s b) A)
    (m : genericLabel V M.carrier N) (i : V.mem N A)
    (n : Checked V M.carrier V.omega a) (j : V.mem a A)
    (d : q ∈ G) (z : Interpret V M.edges (push N (push a s)) φ q) :
    fixedDecision V U (V.app f M.carrier) (V.app f M.edges) (V.app f q) (V.app f ∘ r₀) φ ∧
      V.mem (V.app f q) B ∧ sampled V Y f B φ r₀ := by
  have qa := (e.elect.localF.inside _ d).1
  have qb : V.app f q ∈ ownFilter V A f G := ⟨_,qa,d,rfl⟩
  refine ⟨⟨(e.generic.inside _ qb).2,?_⟩,(e.visible _).mpr ⟨_,qb,rfl⟩,
    (e.sampled_iff List.mem_cons_self m i n j w u t).mpr ⟨_,d,z⟩⟩
  intro B' k y
  obtain ⟨Y',e'⟩ := e.hull.switch e.elect.hasP e.elect.hasL k
  exact ⟨_,e'.pair i m,e'.small,
    (e'.sampled_iff List.mem_cons_self m i n j w u t).mpr ⟨q,⟨qa,y⟩,z⟩⟩

theorem fixedDecision.all (a : fixedDecision V U P L q r₀ φ)
    (c : forcingPair V U Y P L B) (i : V.mem q B) :
    Sat V Y (push B (push V.omega r₀)) φ := by
  obtain ⟨Y',b,_,j⟩ := a.2 _ c.generic i
  exact entireRange.unique b.values c.values ▸ j

end IU13B2.Dyadic.InternalTree.Loom
