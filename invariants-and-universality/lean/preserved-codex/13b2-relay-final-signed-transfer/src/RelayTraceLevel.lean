import RelayTracePresentation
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

def levelWorks (V : ZFCModel.{0}) (X L Y K f g i j : V.obj) :=
  ∃ Q R A B, Cut V X i Q ∧ Cut V Y j R ∧ Rise.Restricted V L Q A ∧ Rise.Restricted V K R B ∧
    pairRoute V Q A R B f g i j

theorem dLevelWorks (V : ZFCModel.{0}) (X L Y K f g i j : Nat) :
    V.D (fun s => levelWorks V (s X) (s L) (s Y) (s K) (s f) (s g) (s i) (s j)) := by
  have dRestrict (a b c : Nat) : V.D (fun s => Rise.Restricted V (s a) (s b) (s c)) :=
    ⟨_,(restrictF a b c).choose_spec V⟩
  have dCutA (a b c : Nat) : V.D (fun s => Cut V (s a) (s b) (s c)) :=
    ⟨_,(cutF a b c).choose_spec V⟩
  unfold levelWorks
  repeat first | apply dRestrict | apply dCutA | apply dPairRoute | apply D.both | apply D.some

theorem works_iff [Countable V.obj] (x : OrderOn V X L) (y : OrderOn V Y K)
    (c : Cut V X i Q) (d : Cut V Y j R)
    (M : Presentation (internalOrder (cut_order x c)))
    (N : Presentation (internalOrder (cut_order y d))) :
    levelWorks V X L Y K f g i j ↔ TwoWays M N f g i j := by
  constructor
  · rintro ⟨Q',R',A,B,c',d',u,v,h⟩
    obtain rfl := Rise.cut_unique c c'
    obtain rfl := Rise.cut_unique d d'
    let a : Presentation (internalOrder (cut_order x c)) := ⟨Q,A,fun _ => Iff.rfl,u⟩
    let b : Presentation (internalOrder (cut_order y d)) := ⟨R,B,fun _ => Iff.rfl,v⟩
    exact ways_change a M b N ((two_ways_code a b).mpr h)
  intro l
  have q : M.carrier = Q := V.laws.ext _ _ fun _ => M.valid _
  have r : N.carrier = R := V.laws.ext _ _ fun _ => N.valid _
  have s := (two_ways_code M N).mp l
  rw [q,r] at s
  exact ⟨Q,R,M.edges,N.edges,c,d,M.edge,N.edge,s⟩

theorem level_induction [Countable V.obj] (d : Offset V a g)
    (step : ∀ i, V.mem i V.omegaTwo →
      (∀ j, V.mem j i → levelWorks V X L Y K f g (V.app g j) j) →
      levelWorks V X L Y K f g (V.app g i) i) :
    ∀ i, V.mem i V.omegaTwo → levelWorks V X L Y K f g (V.app g i) i := by
  obtain ⟨B,t⟩ := V.cut V.omegaTwo (push X (push L (push Y (push K (push f (V.env g))))))
    (fun s => ∃ r, V.atPair (s 6) (s 0) r ∧ ¬ levelWorks V (s 1) (s 2) (s 3) (s 4)
      (s 5) (s 6) r (s 0)) (by
        apply D.some
        apply D.both (D.atPair V 7 1 0)
        exact (dLevelWorks V 2 3 4 5 6 7 0 1).neg)
  intro i m
  by_contra no
  have miss (x) (h : V.mem x V.omegaTwo) (z : ¬ levelWorks V X L Y K f g (V.app g x) x) :=
    (t x).mpr ⟨h,_,(d.map.2 x h).2,z⟩
  obtain ⟨x,k,l⟩ := V.laws.foundation _ (nonempty_set (miss _ m no))
  obtain ⟨u,v,w,r⟩ := (t _).mp k
  obtain rfl := map_at d.map w
  exact r (step _ u (fun j h => Classical.byContradiction fun n =>
    l _ h (miss _ (V.laws.omegaTwo_spec.1.1.1 _ u _ h) n)))

end IU13B2.Dyadic.InternalTree.Loom
