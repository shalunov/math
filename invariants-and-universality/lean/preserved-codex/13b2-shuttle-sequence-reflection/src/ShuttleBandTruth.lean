import ShuttleSignedGraph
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

variable {K₀ J₀ : V.obj} {t' Y' : E.obj}
variable (b' : NetworkPins V U A f i Z X R K₀ J₀)

def BandLit (V : ZFCModel.{0}) (A f i z o w t p : V.obj) :=
  (∃ n, p = V.ordered z n ∧ V.mem n t) ∨
  (∃ n, p = V.ordered w n ∧ ¬ V.mem n t) ∨
  ∃ x j d L K a b u, d = V.ordered x j ∧ p = V.ordered o d ∧
    a = V.ordered A L ∧ b = V.ordered K i ∧ u = V.ordered a b ∧
    V.atPair f x u ∧ Lit V A L K t j

def inBand (e : Inclusion V E) (A f i : V.obj) (t : E.obj) (p : V.obj) :=
  BandLit E (e.j A) (e.j f) (e.j i) (e.j V.empty) (e.j V.one) (e.j V.two) t (e.j p)

theorem lit_set (e : Inclusion V E) (A f i X : V.obj) (t : E.obj) :
    ∃ F, E.sub F (e.j X) ∧ ∀ p, V.mem p X → (E.mem (e.j p) F ↔ inBand e A f i t p) := by
  obtain ⟨F,h⟩ := E.cut (e.j X) (push (e.j A) (push (e.j f) (push (e.j i) (push (e.j V.empty)
    (push (e.j V.one) (push (e.j V.two) (E.env t)))))))
    (fun s => BandLit E (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0))
    (by unfold BandLit; repeat first | apply dLit | apply D.some | apply D.both | apply D.either | apply D.orderedEq | apply D.atPair | apply D.atom | apply D.neg)
  exact ⟨F,fun _ m => ((h _).mp m).1,fun _ m => (h _).trans (and_iff_right ((e.mem _ _).mpr m))⟩

theorem in_port (e : Inclusion V E) (A f i : V.obj) (t : E.obj) (n : V.obj) :
    inBand e A f i t (port V n) ↔ E.mem (e.j n) t := by
  unfold inBand BandLit port
  rw [e.ordered]
  constructor
  · rintro (⟨_,h,m⟩|⟨_,h,_⟩|⟨_,_,_,_,_,_,_,_,_,h,_⟩)
    · obtain rfl := (ordered_inj (M := E) h).2
      exact m
    · exact (zero_ne_two V (e.inj _ _ (ordered_inj (M := E) h).1)).elim
    exact (zero_ne_one V (e.inj _ _ (ordered_inj (M := E) h).1)).elim
  exact fun h => .inl ⟨_,rfl,h⟩

end IU13B2.Dyadic.InternalTree.Loom
