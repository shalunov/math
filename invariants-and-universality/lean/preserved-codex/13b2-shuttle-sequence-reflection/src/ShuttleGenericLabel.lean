import ShuttlePreserved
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

def genericLabel (V : ZFCModel.{0}) (P N : V.obj) :=
  (∀ p, V.mem p P → ∃ u, V.atPair N u p) ∧
  ∀ u p, V.atPair N u p → Checked V P p u

theorem dGenericLabel (V : ZFCModel.{0}) (P N : Nat) :
    V.D (fun s => genericLabel V (s P) (s N)) := by
  unfold genericLabel
  repeat first | apply dChecked | apply ZFCModel.D.atom | apply ZFCModel.D.atPair |
    apply ZFCModel.D.some | apply ZFCModel.D.both | apply ZFCModel.D.every | apply ZFCModel.D.imp

theorem generic_label (V : ZFCModel.{0}) (P : V.obj) : ∃ N, genericLabel V P N := by
  obtain ⟨T,h,l⟩ := IU11121.Extension.family (x := P) (fun x _ => labels_total V P x)
  obtain ⟨N,r⟩ := V.relate (V.sUnion (V.sUnion T)) P (V.env T)
    (fun s => V.atPair (s 2) (s 1) (s 0)) (by int16410)
  refine ⟨N,?_,?_⟩
  · intro p m
    obtain ⟨u,i⟩ := l _ m
    exact ⟨_,(r.2 _ _ (IU11121.Extension.second_bound i) m).mpr i⟩
  intro u p e
  obtain ⟨_,_,q,k,l'⟩ := r.1 _ e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l'
  exact ⟨T,h,(r.2 _ _ q k).mp e⟩

theorem label_interpretation (M : Presentation O) (n : genericLabel V M.carrier N)
    (g : Generic O G) : g.name N = filterObj M g := by
  apply extensional M g
  intro z
  rw [g.members,filter_mem]
  constructor
  · rintro ⟨u,p,h,j,rfl⟩
    exact ⟨p,h,check_eq M g (n.2 _ _ j)⟩
  rintro ⟨p,h,rfl⟩
  obtain ⟨u,j⟩ := n.1 _ ((M.valid _).mpr (g.valid _ h))
  exact ⟨u,p,h,j,(check_eq M g (n.2 _ _ j)).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
