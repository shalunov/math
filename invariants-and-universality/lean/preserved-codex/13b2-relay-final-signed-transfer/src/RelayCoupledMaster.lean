import RelayDirected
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

theorem filtered_visible (e : Inclusion V E) (m : Visible e G₀ G) (T : V.obj) :
    ∃ B, Visible e B (filtered V T G) := by
  obtain ⟨_,h⟩ := E.cut G₀ (E.env (e.j T)) (fun s => E.mem (s 0) (s 1)) (by int16410)
  refine ⟨_,fun z => (h _).trans ?_⟩
  constructor
  · rintro ⟨i,j⟩
    obtain ⟨_,n,rfl⟩ := (m _).mp i
    exact ⟨_,⟨n,(e.mem _ _).mp j⟩,rfl⟩
  rintro ⟨_,⟨n,t⟩,rfl⟩
  exact ⟨(m _).mpr ⟨_,n,rfl⟩,(e.mem _ _).mpr t⟩

def jointLift (W : Stock V) (U X P Q S T L p x : V.obj) :=
  ∃ F f B u R, LiftPair W U X P Q S p x F f B u R ∧
    ∀ G, ∀ _ : Generic (tripleOrder W) G, V.ordered (V.sUnion F) x ∈ G →
      V.ordered p x ∈ filtered V T G ∧ LocalFilter V T L U (filtered V T G) ∧
        ∀ E : ZFCModel.{0}, ∀ e : Inclusion V E, ∀ G₀, Visible e G₀ G →
          ∃ B, Visible e B (filtered V T G)

theorem TripleDomain.joint (u : TripleDomain V U P Q T L)
    (o : CandidateOps V U) (c : CoveredCut V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (q : V.mem Q U) (v : ValidStems W S) (s : V.mem S U)
    (j : Count V U) (m : V.mem (V.ordered p x) T) : jointLift W U X P Q S T L p x := by
  obtain ⟨b,i,k⟩ := triple_simple.mp (u.big r w m)
  obtain ⟨_,_,_,_,_,l⟩ := lift_pair o c r w q v s j (u.small m).1 (u.small m).2.1 k
  refine ⟨_,_,_,_,_,l,?_⟩
  intro G h a
  have d := l.1
  have y := l.2.2.1
  have z := projects h a
  have start : V.ordered p x ∈ filtered V T G := ⟨h.weaker _ a _ l.2.2.2.1,m⟩
  refine ⟨start,⟨fun _ t => ⟨r.model.transitive _ u.stock _ t.2,t.2⟩,⟨_,start⟩,?_,
    fun _ t _ v => u.directed o.1.1.1.toBasis r w d y h z t v,
    u.hits o c r w q v s d y h z⟩,fun _ e _ k => filtered_visible e k T⟩
  exact fun _ t _ _ n a => ⟨h.weaker _ t.1 _ ((u.step r w t.2 n).mp a),n⟩

end IU13B2.Dyadic.InternalTree.Loom
