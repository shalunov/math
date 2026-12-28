import RelayPressIdentity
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

open IU13B1.Reflection

variable {sys : System V P L T D₀ φ ψ}
    {M₁ : Presentation (internalOrder sys.iter.orderOn)} {g₁ : Generic (internalOrder sys.iter.orderOn) G}
    {D₁ : (extension M₁ g₁).obj}

theorem ActualRows.pressing (t : ActualRows sys M₁ g₁ R Y D₁) (hc : CH V)
    {π A : (extension M₁ g₁).obj} (d : Grid (extension M₁ g₁) π) (l : List Formula) :
    let E := extension M₁ g₁
    fixedSigns E A l ∨ ∃ B, Bank13B2.Club E B ∧ ∀ i, E.mem i B → E.Cofinality E.omegaOne i →
      ∀ z, E.mem z (E.app D₁ i) → ¬ representsAt E A D₁ π l i z := by
  intro E
  obtain ⟨K,k⟩ := representing_relation E A D₁ π l
  obtain ⟨S,h⟩ := fitting_set E D₁ K
  by_cases j : Stationary E S
  · left
    obtain ⟨_,q⟩ := E.relate S (C E) (push D₁ (E.env K))
      (fun s => rowOf E (s 2) (s 0) (s 1) ∧ E.atPair (s 3) (s 0) (s 1))
      (by unfold rowOf; int16410)
    obtain ⟨f,m,b⟩ := select q (by
      intro a i
      obtain ⟨a₀,_,x,v,u⟩ := (h _).mp i
      exact ⟨x,t.rows.contains a₀ ((t.rows.row a₀).mp v),v,u⟩)
    obtain ⟨_,T,z,X,_,w,sub,_,_,r,u,y⟩ :=
      freeze j m t.rows.graph (t.small hc) (fun i g => by
        obtain ⟨i₀,cf,_⟩ := (h _).mp g
        obtain ⟨a,v,c⟩ := t.prior hc i₀ cf ((t.rows.row i₀).mp (b _ g).1)
        exact ⟨_,v,c a v (fun _ p => p)⟩)
    refine t.frozen_signs hc d u (fun _ h => w.1 _ (r _ h)) (z := z) ?_
    intro i l
    have v := (j.1 i)
    have r₀ : E.mem i S := sub _ (r _ l)
    rw [←y _ l]
    exact (k.2 _ _ (v r₀) (m.2 _ r₀).1).mp (b _ r₀).2
  right
  obtain ⟨B,w⟩ := not_forall.mp (fun n => j ⟨fun _ x => ((h _).mp x).1,n⟩)
  have p := not_imp.mp w
  refine ⟨B,p.1,?_⟩
  intro i a cf z e u
  have b := p.1.sub _ a
  have v := (k.2 _ _ b (t.rows.contains b e)).mpr u
  exact p.2 ⟨i,(h _).mpr ⟨b,cf,z,(t.rows.row b).mpr e,v⟩,a⟩

end IU13B2.Dyadic.InternalTree.Loom
