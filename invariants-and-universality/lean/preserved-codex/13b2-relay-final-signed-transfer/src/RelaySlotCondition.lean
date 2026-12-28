import RelaySlotFamily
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

theorem slot_condition [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (u : V.sub S V.omegaTwo) (cnt : Count V S) (θ : Formula) (x : V.obj) :
    ∃ f, V.mem f P ∧ (∀ a, support V f a ↔ V.mem a S) ∧
     ∀ a w, V.atPair f a w → slotFamily V P L T V.empty θ x a w := by
  obtain ⟨f,m,z⟩ := slot_family sys u θ x
  obtain ⟨d,k⟩ := map_support u cnt m
  have y (a w) (i : V.atPair f a w) : slotFamily V P L T V.empty θ x a w := by
    rw [←map_at m i]
    exact z _ ((k _).mp ⟨w,i⟩)
  refine ⟨f,no_bad_coordinate sys.iter d ?_,k,y⟩
  intro a w j i b
  obtain ⟨_,_,_,_,_,_,r,_⟩ := y _ _ i
  obtain ⟨q,v⟩ := prefix_exists V f a
  have h := allowed_prefix v (ord_mem V.laws.omegaTwo_spec.1.1 j) d b sys.iter
  exact ⟨q,_,v,rfl,sys.iter.strengthen a w V.empty q j (blank sys.iter) h
    (fun _ ⟨_,t⟩ => (V.laws.empty_spec _ t).elim) (prefix_early v) (at_blank sys.iter h) r⟩

def Parametric (D : (E : ZFCModel.{0}) → E.obj → E.obj → Prop) :=
  Uniform (fun E σ => D E (σ 1) (σ 0))

theorem slot_result (it : Iteration V P L T D₀)
    {D' : (E : ZFCModel.{0}) → E.obj → E.obj → Prop} (t₀ : Parametric D')
    (z : slotFamily V P L T V.empty (Classical.choose t₀) x a w)
    (j : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (M : Presentation (internalOrder (cut_order it.orderOn c)))
    (g : Generic (internalOrder (cut_order it.orderOn c)) G) :
    let E := extension M g
    let h := E.ordered (g.name x) ((checkInclusion M g).j a)
    permitted V T a G w ∧ ((∃ v, permitted V T a G v ∧ D' E h (g.name v)) → D' E h (g.name w)) := by
  intro E h
  obtain ⟨Q',H,b,c',d,k,y⟩ := z
  obtain rfl := Rise.cut_unique c c'
  obtain ⟨r,i⟩ := (to_meets M g).inhabited
  have blankG : V.empty ∈ G :=
    g.weaker _ i _ ⟨g.valid _ i,blank_at it c,at_blank it ((c _).mp (g.valid _ i)).1⟩
  refine ⟨⟨_,blankG,y.1⟩,?_⟩
  rintro ⟨v,hv,r⟩
  let N : Presentation (internalOrder (cut_order it.orderOn c)) := ⟨Q,H,fun _ => Iff.rfl,d⟩
  have b₀ : g.name b = h := by
    have eq : N.carrier = M.carrier :=
      V.laws.ext _ _ fun p => (N.valid p).trans (M.valid p).symm
    have k' : slotParam V M.carrier x a b := eq ▸ (show slotParam V N.carrier x a b from k)
    exact k'.read M g
  have test (u : V.obj) :
      Formula.holds g.mem (g.name ∘ Arg V u b b) (Classical.choose t₀) ↔ D' E h (g.name u) := by
    rw [←b₀]
    exact Classical.choose_spec t₀ E (g.name ∘ Arg V u b b)
  exact (test _).mp (slot_sound it j c d y g blankG hv ((test _).mpr r))

end IU13B2.Dyadic.InternalTree.Loom
