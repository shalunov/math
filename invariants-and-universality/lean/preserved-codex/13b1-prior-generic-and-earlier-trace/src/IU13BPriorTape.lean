import IU13BPriorPreserved

namespace IU13B1.Prior
open IU13B1.Hulls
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
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {h : V.obj} {env : Env V}
variable {α : Property}

def Tape (V : ZFCModel.{0}) (P o K σ : V.obj) :=
  (∀ x p, V.atPair σ x p → ∃ n, V.mem n o ∧ Checked V P n x ∧ V.atPair K n p) ∧
  (∀ n p, V.atPair K n p → V.mem n o → V.mem p P → ∃ x, Checked V P n x ∧ V.atPair σ x p)

theorem tape_up (V : ZFCModel.{0}) :
    Certificate.Up V (fun s => Tape V (s 0) (s 1) (s 2) (s 3)) := by
  unfold Tape
  apply Certificate.Up.both
  · apply Certificate.Up.all₂
    · apply Certificate.Up.guard (Certificate.edge V 5 1 0)
      apply Certificate.Up.some
      exact (atom V 0 4).up.both ((upCheck V 3 0 2).both (Certificate.edge V 5 0 1).up)
    exact fun _ t _ m _ _ n => entry_inside t (m 3) (not_imp.mp n).1
  apply Certificate.Up.all₂
  · apply Certificate.Up.guard (Certificate.edge V 4 1 0)
    apply Certificate.Up.guard (atom V 1 3)
    apply Certificate.Up.guard (atom V 0 2)
    apply Certificate.Up.some
    exact (upCheck V 3 2 0).both (Certificate.edge V 6 0 1).up
  exact fun _ t _ m _ _ n => entry_inside t (m 2) (not_imp.mp n).1

theorem tape (M : Presentation Ω) (K : V.obj) : ∃ σ, Tape V M.carrier V.omega K σ := by
  obtain ⟨T,l,h⟩ := family (x := V.omega) (fun i _ => labels_total V M.carrier i)
  obtain ⟨Y,k⟩ := V.relate (V.sUnion (V.sUnion T)) M.carrier
    (push V.omega (push T (V.env K)))
    (fun s => ∃ i, V.mem i (s 2) ∧ V.atPair (s 3) i (s 0) ∧ V.atPair (s 4) i (s 1))
    (by int16410)
  change V.Rel _ _ Y (fun x p => ∃ i, V.mem i V.omega ∧ V.atPair T i x ∧ V.atPair K i p) at k
  refine ⟨Y,?_,?_⟩
  · intro v p e
    obtain ⟨a,b,m₁,m₂,u⟩ := k.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) u
    obtain ⟨i,hi,t,d⟩ := (k.2 _ _ m₁ m₂).mp e
    exact ⟨i,hi,⟨T,l,t⟩,d⟩
  intro i p d hi j
  obtain ⟨v,t⟩ := h _ hi
  exact ⟨v,⟨T,l,t⟩,(k.2 _ _ (second_bound t) j).mpr ⟨i,hi,t,d⟩⟩

end IU13B1.Prior
