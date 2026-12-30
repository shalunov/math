import RelayLineUsual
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

theorem sigmaOn.gathered (h : sigmaOn V X S) (m : V.Map f X X₁)
    (w : V.Map F V.omega (V.power X₁)) (p : ∀ i, V.mem i V.omega → Accepts V X f S (V.app F i))
    (l : UnionOf V F U) : Accepts V X f S U := by
  obtain ⟨_,q⟩ := V.relate V.omega S (push F (push X (V.env f)))
    (fun s => ∃ A, V.atPair (s 2) (s 0) A ∧ Pulls V (s 3) (s 4) A (s 1))
    (by unfold Pulls; int16410)
  change V.Rel V.omega S _ (fun i B => ∃ A, V.atPair F i A ∧ Pulls V X f A B) at q
  obtain ⟨g,d,e⟩ := select q (fun i k => by
    obtain ⟨_,b,t⟩ := p _ k
    exact ⟨_,b,_,(w.2 _ k).2,t⟩)
  obtain ⟨Y,y⟩ := inverse V X f U
  refine ⟨_,h.gather g Y d ?_,y⟩
  intro x
  rw [(pulls_iff m).mp y,l]
  constructor
  · rintro ⟨b,i,k,r⟩
    obtain ⟨_,t,z⟩ := e i k
    exact ⟨_,k,((pulls_iff m).mp z _).mpr ⟨b,(map_at w t) ▸ r⟩⟩
  rintro ⟨i,k,r⟩
  obtain ⟨_,t,z⟩ := e i k
  obtain ⟨b,a⟩ := ((pulls_iff m).mp z _).mp r
  exact ⟨b,i,k,by rwa [map_at w t]⟩

theorem sigmaOn.acceptsBorel {G : V.obj → Prop} (h : sigmaOn V X S) (m : V.Map f X X₁)
    (p : ∀ O, G O → V.sub O X₁ ∧ Accepts V X f S O)
    (k : borelOn V X₁ G A) (l : Pulls V X f A B) : V.mem B S := by
  obtain ⟨R,r⟩ := V.cut (V.power X₁) (push X (push f (V.env S)))
    (fun s => Accepts V (s 1) (s 2) (s 3) (s 0)) (by unfold Accepts Pulls; int16410)
  have w (A) : V.mem A R ↔ V.sub A X₁ ∧ Accepts V X f S A :=
    (r _).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  have s : sigmaOn V X₁ R := by
    refine ⟨fun _ b => ((r _).mp b).1,?_,?_,?_⟩
    · intro C₀ D c t
      obtain ⟨_,U,b,q⟩ := (w _).mp c
      obtain ⟨Y,y⟩ := inverse V X f D
      refine (w _).mpr ⟨fun _ j => ((t _).mp j).1,Y,h.complement _ _ b ?_,y⟩
      intro x
      rw [(pulls_iff m).mp y,t,(pulls_iff m).mp q]
      exact and_congr_right fun a => by rw [and_iff_right (m.2 _ a).1,and_iff_right a]
    · intro C₀ D U c d t
      obtain ⟨z,_,b,q⟩ := (w _).mp c
      obtain ⟨_,_,i,j⟩ := (w _).mp d
      obtain ⟨Y,y⟩ := inverse V X f U
      refine (w _).mpr ⟨fun _ b => z _ ((t _).mp b).1,Y,h.meet _ _ _ b i ?_,y⟩
      intro x
      rw [(pulls_iff m).mp y,t,(pulls_iff m).mp q,(pulls_iff m).mp j]
      tauto
    intro F U a t
    refine (w _).mpr ⟨?_,h.gathered m ⟨a.1,fun _ i => ⟨((r _).mp (a.2 _ i).1).1,(a.2 _ i).2⟩⟩ (fun _ u => ((w _).mp (a.2 _ u).1).2) t⟩
    intro x b
    obtain ⟨_,i,j⟩ := (t _).mp b
    exact ((w _).mp (a.2 _ i).1).1 _ j
  obtain ⟨Y,b,q⟩ := ((w _).mp (k.2 _ s (fun _ g => (w _).mpr (p _ g)))).2
  have eq : Y = B := V.laws.ext _ _ fun x => (q x).trans (l x).symm
  exact eq ▸ b


def orderBorelMap (V : ZFCModel.{0}) (Y f : V.obj) :=
  V.Map f Y Y ∧ ∀ B, borelOn V Y (orderLineOpen V Y) B →
    orderEvent V Y (fun x => V.mem (V.app f x) B)

theorem orderContinuous.borel (m : orderContinuous V Y f) : orderBorelMap V Y f := by
  refine ⟨m.1,?_⟩
  intro B p
  obtain ⟨D,d⟩ := pullSubset V Y f B
  refine ⟨D,⟨fun _ e => ((d _).mp e).1,?_⟩,fun _ a => ((pulls_iff m.1).mp d _).trans (and_iff_right a)⟩
  intro S s o
  apply s.acceptsBorel m.1 _ p d
  intro A q
  obtain ⟨_,t⟩ := pullSubset V Y f A
  exact ⟨q.1,_,o _ (m.2 _ _ q t),t⟩

end IU13B2.Dyadic.InternalTree.Loom
