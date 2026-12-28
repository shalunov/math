import IU13BMovePacket

namespace IU13B1.Motion
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short

open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}

open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}

variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}

variable {A₀ : Stock V} {w m h i c e C' a' p' q' : V.obj} {yes : Bool} {θ : Formula}

variable (o : Desk A₀ T X P Q S)


/-- Literal restriction on first assignments, old labels and the whole comparison. -/
structure Frame (A₀ : Stock V) (P Q C' E : V.obj) : Prop where
  points : ∀ z, V.mem z C' ↔ Triple A₀ z ∧
    ∃ p q, V.mem p P ∧ V.mem q Q ∧ z = V.ordered p q
  edge : ∀ u v, V.atPair E u v ↔ V.mem u C' ∧ V.mem v C' ∧
    StepBelow V V.omega (C V) u v

variable (m₀ : Frame A₀ P Q C' E)
include m₀
theorem Frame.split (i : V.mem p C') :
    ∃ a s J, V.mem a P ∧ V.mem (V.ordered s J) Q ∧
      Triple A₀ (V.ordered a (V.ordered s J)) ∧ p = V.ordered a (V.ordered s J) := by
  obtain ⟨t,a,q,b,c,rfl⟩ := (m₀.points _).mp i
  obtain ⟨s,J,_,rfl⟩ := split_stock A₀ (triple_simple.mp t).2.1
  exact ⟨a,s,J,b,c,t,rfl⟩

theorem Frame.step (r : V.atPair E p q) :
    Refines (tripleOrder A₀) p q := by
  obtain ⟨a,b,c⟩ := (m₀.edge _ _).mp r
  exact ⟨((m₀.points _).mp a).1,((m₀.points _).mp b).1,c⟩

theorem Frame.packet_row (ha : V.mem a P) (g : DenseOn V C' E D)
    (r : Register V P Q S D a B) (ij : V.mem J T) (il : V.mem L T)
    (is₀ : V.mem s T) (u : Cross.Packet A₀ a s J L) (k : Desk A₀ T X P Q S) :
    ∃ t K, V.mem (V.ordered t K) B ∧
      Compare V V.omega (C V) L t (V.sUnion (V.pair K J)) s J := by
  obtain ⟨b,hb,ab,lb,j⟩ := k.packet ha ij il u
  have y := (k.labels _).mpr ⟨k.ops.ordered is₀ ij,(stock_pair _ _ _).mpr u.1⟩
  obtain ⟨p,d,pb⟩ := g.2 _ ((m₀.points _).mpr ⟨j,_,_,hb,y,rfl⟩)
  obtain ⟨v,t,I,w,z,c,rfl⟩ := m₀.split (g.1 _ d)
  obtain ⟨bv,e⟩ := (step_simple _ _ _ _ _).mp (m₀.step pb).2.2
  have v₀ := k.roster.ok w
  have l := ((triple_iff _ _ _ _).mp c).2.1
  obtain ⟨K,h⟩ := r.2.2 t ((k.stems _).mpr ⟨l.1,l.2.2⟩) _ z _ w d
    (fun bad => bad.blocks v₀ (down ab bv) (refl v))
  have e₀ := revert_compare v₀ (down lb bv) (fun _ q => ⟨_,(u.2.1.2 _ q).2⟩)
    ((edge_pair _ _ _ _ _ _ _ _).mp e)
  exact ⟨_,_,h,e₀.1,fun _ a₁ => (union_iff _ _ _ _).mpr (.inr a₁),e₀.2.2⟩

end IU13B1.Motion
