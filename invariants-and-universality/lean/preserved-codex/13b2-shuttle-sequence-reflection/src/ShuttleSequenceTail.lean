import ShuttleSequenceUp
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

def simultaneous (V : ZFCModel.{0}) (n m k : V.obj) :=
  V.Map k V.omegaOne (C V) ∧
    ∀ A B, V.sub A n → V.sub B m → Count V A → Count V B →
    ∃ a, V.mem a V.omegaOne ∧ ∀ b, V.mem b V.omegaOne → V.sub a b →
      bothSigns V A B (V.app k b) V.omega

theorem SignSequence.tail (s : SignSequence V n m f g k) : simultaneous V n m k := by
  refine ⟨s.seq,?_⟩
  intro A B y z a b
  obtain ⟨f',u,p⟩ := count_restrict s.pos y (fun _ h => (s.pos.2 _ (y _ h)).1)
  obtain ⟨g',v,q⟩ := count_restrict s.neg z (fun _ h => (s.neg.2 _ (z _ h)).1)
  obtain ⟨X,d⟩ := image_graph u
  obtain ⟨Y,h⟩ := image_graph v
  obtain ⟨l,c,i⟩ := d a
  obtain ⟨r,t,j⟩ := h b
  obtain ⟨Z,w,e⟩ := count_union c t
  obtain ⟨α,α₀,o⟩ := first_bound (S := Z) (fun _ m => ((e _).mp m).elim (l _) (r _)) w
  refine ⟨_,α₀,?_⟩
  intro β β₀ y'
  refine ⟨(V.laws.power_spec _ _).mp (s.seq.2 _ β₀).1,?_,?_⟩
  · intro x h
    exact (s.law _ β₀).1 _ ⟨y _ h,_,(s.pos.2 _ (y _ h)).2,
      y' _ (o _ ((e _).mpr (.inl ((i _).mpr ⟨_,h,p _ h⟩))))⟩
  intro x h
  exact (s.law _ β₀).2 _ ⟨z _ h,_,(s.neg.2 _ (z _ h)).2,
    y' _ (o _ ((e _).mpr (.inr ((j _).mpr ⟨_,h,q _ h⟩))))⟩

theorem SignSequence.shared (s : SignSequence V n m f g k) (e : Inclusion V E)
    (o : e.j V.omegaOne = E.omegaOne) :
    simultaneous E (e.j n) (e.j m) (e.j k) ∧
      ∀ x, E.mem x E.omegaOne → ∃ a, V.mem a V.omegaOne ∧ e.j a = x ∧
        E.app (e.j k) x = e.j (V.app k a) := by
  refine ⟨(s.up e o).tail,?_⟩
  intro x u
  rw [←o] at u
  obtain ⟨_,l,rfl⟩ := (e.members _ _).mp u
  exact ⟨_,l,rfl,lift_app e s.seq l⟩

end IU13B2.Dyadic.InternalTree.Loom
