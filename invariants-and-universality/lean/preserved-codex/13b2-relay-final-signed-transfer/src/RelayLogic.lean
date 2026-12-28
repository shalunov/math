import RelayActual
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

abbrev LocalProperty := (V : ZFCModel.{0}) → V.obj → (Nat → V.obj) → Prop

def codesIn (P : LocalProperty) :=
  ∃ φ, ∀ V : ZFCModel.{0}, ∀ H, V.isTrans H → ∀ r : Nat → V.obj,
    (∀ n, V.mem (r n) H) → (Sat V H r φ ↔ P V H r)

theorem ciMem (i j : Nat) : codesIn (fun V _ r => V.mem (r i) (r j)) :=
  ⟨.mem i j,fun _ _ _ _ _ => Iff.rfl⟩

theorem ciEq (i j : Nat) : codesIn (fun _ _ r => r i = r j) :=
  ⟨.eq i j,fun _ _ _ _ _ => Iff.rfl⟩

theorem ciEntry (i j k : Nat) : codesIn (fun V _ r => V.atPair (r i) (r j) (r k)) :=
  ⟨entry i j k,fun _ _ h r m => inside_entry h r i j k (m i) (m j) (m k)⟩

theorem ciOrdered (i j k : Nat) : codesIn (fun V _ r => r i = V.ordered (r j) (r k)) :=
  ⟨IU11121.Forcing.Syntax.ordered j k i,fun _ _ h r m =>
    inside_ordered h r j k i (m j) (m k) (m i)⟩

theorem ciSub (i j : Nat) : codesIn (fun V _ r => V.sub (r i) (r j)) :=
  ⟨subset i j,fun _ _ h r m => read_subset h r i j (m i)⟩

theorem ciAnd {J K : LocalProperty} (i : codesIn J) (j : codesIn K) :
    codesIn (fun V H r => J V H r ∧ K V H r) := by
  obtain ⟨a,u⟩ := i
  obtain ⟨b,v⟩ := j
  exact ⟨both a b,fun V H h r m =>
    (inside_both _ _ _ _ _).trans (and_congr (u V H h r m) (v V H h r m))⟩

theorem ciImp {J K : LocalProperty} (i : codesIn J) (j : codesIn K) :
    codesIn (fun V H r => J V H r → K V H r) := by
  obtain ⟨a,u⟩ := i
  obtain ⟨b,v⟩ := j
  exact ⟨.imp a b,fun V H h r m => imp_congr (u V H h r m) (v V H h r m)⟩

theorem ciIff {J K : LocalProperty} (i : codesIn J) (j : codesIn K) :
    codesIn (fun V H r => J V H r ↔ K V H r) := by
  obtain ⟨a,u⟩ := i
  obtain ⟨b,v⟩ := j
  exact ⟨iffF a b,fun V H h r m =>
    (inside_iff _ _ _ _ _).trans (iff_congr (u V H h r m) (v V H h r m))⟩

theorem ciNot {J : LocalProperty} (i : codesIn J) :
    codesIn (fun V H r => ¬ J V H r) := by
  obtain ⟨a,u⟩ := i
  exact ⟨.imp a .bot,fun V H h r m => not_congr (u V H h r m)⟩

theorem in_push (r : Nat → V.obj) (m : ∀ n, V.mem (r n) H) (a : V.mem x H) :
    ∀ n, V.mem (push x r n) H := by
  rintro (_|n)
  · exact a
  exact m n

theorem ciAll {J : LocalProperty} (i : codesIn J) :
    codesIn (fun V H r => ∀ x, V.mem x H → J V H (push x r)) := by
  obtain ⟨a,u⟩ := i
  exact ⟨.all a,fun V H h r m =>
    forall_congr' fun _ => forall_congr' fun y => u V H h _ (in_push r m y)⟩

theorem ciSome {J : LocalProperty} (i : codesIn J) :
    codesIn (fun V H r => ∃ x, V.mem x H ∧ J V H (push x r)) := by
  obtain ⟨a,u⟩ := i
  exact ⟨ex a,fun V H h r m => (inside_ex _ _ _ _).trans
    (exists_congr fun _ => and_congr_right fun y => u V H h _ (in_push r m y))⟩

end IU13B2.Dyadic.InternalTree.Loom
