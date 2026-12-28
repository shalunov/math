import IU13BGapFirst

namespace IU13B1.Gap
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

open IU13B1.Prior


def CompleteAt (N : Presentation Ω) (A U f : V.obj) :=
  ∀ F, Reading.LocalFilter V N.carrier N.edges A F →
    Induced V U (V.app f N.carrier) (V.app f N.edges) (Collected V A f F)

theorem completeness (M : Presentation Ω) (u : V.isTrans H)
    (c : Fragment.Collapse V H A U f (Supports.forms l₀))
    (p' : V.mem M.carrier A) (e : V.mem M.edges A)
    (pow : V.mem (V.power M.carrier) A) (w : Resolver V M.carrier M.edges z) (m : V.mem z A) :
    CompleteAt M A U f := by
  intro F k
  have a : Reading.Trace V A F = F := by
    ext x
    exact ⟨fun i => i.2,fun i => ⟨(k.inside _ i).1,i⟩⟩
  exact Supports.induced M u c p' e pow w m (by rw [a]; exact k)

theorem lock_any (w : Fragment.Collapse V H A U f l₀) (high : V.isTrans H)
    (miss : Causal.missed ∈ l₀) (b' : BaseData V E I T R v b)
    (l : ∀ x ∈ [I,T,R,v,b], V.mem x A) : Locked V E I A f V.empty := by
  intro x u y a' g B₀ valid
  have h := b'.ev.trans
  have k := (Certificate.entry_inside h (h _ b'.holds _ y) a').2
  exact prior_fixed w high miss b'.ev b'.children
    (l _ (by simp)) (l _ (by simp)) (l _ (by simp)) (l _ (by simp)) (l _ (by simp)) k g B₀ valid

end IU13B1.Gap
