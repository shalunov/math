import RelaySlotChoice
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

theorem slot_exists [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (j : V.mem a V.omegaTwo) (c : Cut V P a Q) (e : Rise.Restricted V L Q H)
    (p₀ : V.mem p Q) (θ : Formula) (x : V.obj) :
    ∃ w, V.mem w (Rise.Choices V T) ∧ slotChoice V T a H θ x p w := by
  obtain ⟨R,K,N,D',s,r,ch,_,sp⟩ := sys.cells _ j
  have k := restricted_site sys.base s j
  obtain rfl := Rise.cut_unique c k
  let M : Presentation (internalOrder (cut_order sys.iter.orderOn c)) := ⟨Q,H,fun _ => Iff.rfl,e⟩
  have er : Rise.Restricted V L Q K := by
    intro t u
    constructor
    · intro hh
      obtain ⟨i,l⟩ := r.2.1 _ _ hh
      exact ⟨i,l,(sys.base.2.2 _ _ ((c _).mp i).1 ((c _).mp l).1).mpr ((s.2.2 _ _ i l).mp hh)⟩
    rintro ⟨i,l,hh⟩
    exact (s.2.2 _ _ i l).mpr ((sys.base.2.2 _ _ ((c _).mp i).1 ((c _).mp l).1).mp hh)
  let M' : Presentation (internalOrder (cut_order sys.iter.orderOn c)) := ⟨Q,K,fun _ => Iff.rfl,er⟩
  obtain ⟨U,F,d,f,y⟩ := slot_screen sys j c er p₀ θ x
  obtain ⟨v,hv⟩ := always_active sys j c p₀
  obtain ⟨α,H',o,h,b',_⟩ := ch
  obtain ⟨w,act,z⟩ := uniform_child M' sys.firstCode o h b' (((sp.1 _ _).mp hv).2.2) p₀ d f
    (fun t i => ((sp.1 _ _).mp (y _ i).1).2.2)
  have wb : Belongs V K p w N := (IU11121.Extension.interpret_iff M' (.mem 0 1) (push w (V.env N)) p₀).mpr
    ⟨w,⟨_,self p₀,act⟩,.same _ _⟩
  have bw := (sp.1 _ _).mpr ⟨p₀,kid.mpr (child_mem act),wb⟩
  have z₀ := slotChoice_of_child sys.iter j c er bw d y z
  refine ⟨w,Rise.choice_bound bw,bw,?_⟩
  intro u v l h₁ h₂
  have i := (M.edge _ _).mp l
  have ok : offers V θ K x u v :=
    (IU11121.Extension.interpret_iff M' θ (Arg V v x x) i.1).mpr
      ((IU11121.Extension.interpret_iff M θ (Arg V v x x) i.1).mp h₂)
  obtain ⟨t,j₀,g⟩ := z₀.2 u v ((M'.edge _ _).mpr i) h₁ ok
  have h₀ := (M'.edge _ _).mp j₀
  exact ⟨t,(M.edge _ _).mpr h₀,(IU11121.Extension.interpret_iff M θ (Arg V w x x) h₀.1).mpr
    ((IU11121.Extension.interpret_iff M' θ (Arg V w x x) h₀.1).mp g)⟩

end IU13B2.Dyadic.InternalTree.Loom
