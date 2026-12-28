import ShuttleSignedChoice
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

def RestrictedTests (V : ZFCModel.{0}) (A k g D : V.obj) :=
  ∀ x u, V.atPair g x u ↔ V.mem x A ∧ V.mem x (C V) ∧ V.mem u D ∧ u = V.app k x

theorem restrict_tests (h : V.Map k (C V) D) (A : V.obj) : ∃ g, RestrictedTests V A k g D := by
  obtain ⟨g,t⟩ := V.relate (C V) D (push A (V.env k))
    (fun s => V.mem (s 0) (s 2) ∧ V.atPair (s 3) (s 0) (s 1)) (by int16410)
  refine ⟨g,?_⟩
  intro x u
  constructor
  · intro q
    obtain ⟨_,_,a,b,m⟩ := t.1 _ q
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) m
    obtain ⟨r,z⟩ := (t.2 _ _ a b).mp q
    exact ⟨r,a,b,(map_at h z).symm⟩
  rintro ⟨a,b,m,rfl⟩
  exact (t.2 _ _ b m).mpr ⟨a,(h.2 _ b).2⟩

theorem hull_signs (h : V.Map k (C V) D) (u : RestrictedTests V A k g D) (e : Inclusion V E)
    (t : E.obj) : onHull V A Q₀ R₀ B k G e t ↔ E.mem t (C E) ∧
      signTest V Q₀ R₀ B g D G e t True ∧ signTest V Q₀ R₀ B g D G e t False := by
  constructor
  · rintro ⟨m,z⟩
    have law (β : Prop) : signTest V Q₀ R₀ B g D G e t β := by
      rintro w _ ⟨x,y,b,c,d,r,j⟩
      obtain ⟨a,_,_,rfl⟩ := (u _ _).mp d
      exact (z _ _ a b c r).symm.trans j
    exact ⟨m,law True,law False⟩
  rintro ⟨m,p,n⟩
  refine ⟨m,?_⟩
  intro x y a b c w
  have l := (h.2 _ b).1
  have d := (u _ _).mpr ⟨a,b,l,rfl⟩
  by_cases q : V.atPair B x y
  · exact (iff_true_intro q).trans (p _ l ⟨_,_,b,c,d,w,iff_true_intro q⟩).symm
  exact (iff_false_intro q).trans (n _ l ⟨_,_,b,c,d,w,iff_false_intro q⟩).symm

end IU13B2.Dyadic.InternalTree.Loom
