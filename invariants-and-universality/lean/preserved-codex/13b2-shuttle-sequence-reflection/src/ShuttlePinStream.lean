import ShuttlePinFall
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

def PinLine (V : ZFCModel.{0}) (b i : V.obj) :=
  ∀ n F p, V.atPair b i p → p = V.ordered n F →
    V.sub i n ∧ ∀ j m H q, V.mem j i → V.atPair b j q → q = V.ordered m H → V.sub H F

theorem Pinned.line (t : Pinned V X R K J f T L) (w : Branch V T L b)
    (u : V.mem i V.omega) : PinLine V b i := by
  let Z := fun s : Nat → V.obj => PinLine V (s 1) (s 0)
  have d : V.D Z := by unfold Z PinLine IU16410.Sets.sub; int16410
  refine V.induct (V.env b) Z d ?_ ?_ i u
  · intro n F p _ _
    exact ⟨fun _ m => (V.laws.empty_spec _ m).elim,fun _ _ _ _ m => (V.laws.empty_spec _ m).elim⟩
  intro j l ih n F p a c
  have k := V.laws.infinity.1.2 _ l
  obtain ⟨m,H,o,Y,e₀,e₁,g,v⟩ := (t.steps _ _ (w.1.2 _ l).1 (w.1.2 _ k).1).mp (w.2 _ l)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e₁.symm.trans ((map_at w.1 a).trans c))
  obtain ⟨s,h⟩ := ih m H _ (w.1.2 _ l).2 e₀
  have r : V.mem j m ∨ j = m := by
    rcases V.omega_ord.2.2 _ _ l (show V.mem m V.omega from by
      obtain ⟨m',H',eq,w'⟩ := (t.nodes _).mp (w.1.2 _ l).1
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e₀.symm.trans eq)
      exact w'.1) with r|r|r
    · exact .inr r
    · exact .inl r
    exact (not_self (s _ r)).elim
  constructor
  · intro x z
    apply (g _).mpr
    rcases (V.mem_succ _ _).mp z with b'|rfl
    · exact .inl (s _ b')
    exact r
  intro x y B q z a' t'
  rcases (V.mem_succ _ _).mp z with g'|rfl
  · exact fun _ i' => v _ (h x y B q g' a' t' _ i')
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e₀.symm.trans ((map_at w.1 a').trans t'))
  exact v

end IU13B2.Dyadic.InternalTree.Loom
