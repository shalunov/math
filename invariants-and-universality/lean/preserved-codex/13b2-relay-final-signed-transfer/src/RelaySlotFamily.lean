import RelaySlotParam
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

def slotFamily (V : ZFCModel.{0}) (P L T o : V.obj) (θ : Formula) (x a w : V.obj) :=
  ∃ Q H z, Cut V P a Q ∧ Rise.Restricted V L Q H ∧ slotParam V Q x a z ∧
    slotChoice V T a H θ z o w

theorem dSlotFamily (V : ZFCModel.{0}) (θ : Formula) (P L T o x a w : Nat) :
    V.D (fun s => slotFamily V (s P) (s L) (s T) (s o) θ (s x) (s a) (s w)) := by
  have dRestrict (a b c : Nat) : V.D (fun s => Rise.Restricted V (s a) (s b) (s c)) :=
    ⟨_,(restrictF a b c).choose_spec V⟩
  have dCutA (a b c : Nat) : V.D (fun s => Cut V (s a) (s b) (s c)) :=
    ⟨_,(cutF a b c).choose_spec V⟩
  unfold slotFamily
  repeat first | apply dRestrict | apply dCutA | apply dSlotParam | apply dSlotChoice |
    apply D.both | apply D.some

theorem slot_family [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (u : V.sub S V.omegaTwo) (θ : Formula) (x : V.obj) :
    ∃ f, V.Map f S (Rise.Choices V T) ∧
     ∀ a, V.mem a S → slotFamily V P L T V.empty θ x a (V.app f a) := by
  obtain ⟨B,b⟩ := V.relate S (Rise.Choices V T) (push P (push L (push T (push V.empty (V.env x)))))
    (fun s => slotFamily V (s 2) (s 3) (s 4) (s 5) θ (s 6) (s 0) (s 1)) (by apply dSlotFamily)
  change V.Rel S (Rise.Choices V T) B (slotFamily V P L T V.empty θ x) at b
  apply select b
  intro a i
  obtain ⟨Q,c⟩ := cut_exists V P a
  obtain ⟨H,d⟩ := restricted_exists (cut_order sys.iter.orderOn c)
  obtain ⟨z,m⟩ := slot_param V Q x a
  obtain ⟨w,j,v⟩ := slot_exists sys (u _ i) c d (blank_at sys.iter c) θ z
  exact ⟨w,j,_,_,_,c,d,m,v⟩

theorem at_blank (it : Iteration V P L T D₀) (i : V.mem p P) : V.atPair L p V.empty :=
  (it.order _ _ i (blank it)).mpr fun _ _ h => (V.laws.empty_spec _ h).elim

theorem map_support (u : V.sub S V.omegaTwo) (c : Count V S) (m : V.Map f S B) :
    graphCS V f ∧ ∀ a, support V f a ↔ V.mem a S := by
  have d (a v) (h : V.atPair f a v) : V.mem a S := by
    obtain ⟨x,i,r⟩ := m.1 _ h
    exact (ordered_inj (M := V) r).1.symm ▸ i
  have l (a) : support V f a ↔ V.mem a S :=
    ⟨fun ⟨v,h⟩ => d _ v h,fun i => ⟨_,(m.2 _ i).2⟩⟩
  refine ⟨⟨?_,fun _ _ _ h k => (map_at m h).symm.trans (map_at m k),S,u,c,
    fun a => (l a).mp⟩,l⟩
  intro t h
  obtain ⟨x,_,r⟩ := m.1 _ h
  exact ⟨x,_,r⟩

end IU13B2.Dyadic.InternalTree.Loom
