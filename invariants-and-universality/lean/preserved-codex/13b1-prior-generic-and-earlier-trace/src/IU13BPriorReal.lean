import IU13BPriorFrame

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


def Match (V : ZFCModel.{0}) (T A f F I z : V.obj) :=
  ∀ x u, V.mem x T → V.mem x A → V.atPair f x u → z = interpret V F x → z = interpret V I u

theorem matchF (T A f F I z : Nat) : Uniform (fun V s =>
    Match V (s T) (s A) (s f) (s F) (s I) (s z)) := by
  unfold Match
  repeat first | apply valueF | apply memF | apply SyntaxAll.entryF | apply toF | apply allF

variable (e : Frame V T A f F I)
include e

theorem Frame.matches (z : V.obj) :
    Match V T A f F I z ↔ Recovers V T A f F I z := by
  obtain ⟨_,m⟩ := e.mapped
  refine ⟨fun h _ t' a r => (h _ _ t' a (m.2 _ a).2 r.symm).symm,?_⟩
  intro h x u t' a r z'
  rw [←map_at m r,h x t' a z'.symm]

theorem Frame.digit (n' : V.mem n V.omega) : Recovers V T A f F I n := by
  obtain ⟨X,x⟩ := V.cut V.omega (push T (push A (push f (push F (V.env I)))))
    (fun s => ¬Match V (s 1) (s 2) (s 3) (s 4) (s 5) (s 0))
    (by apply ZFCModel.D.neg; exact localD (matchF 1 2 3 4 5 0) V)
  change ∀ z, V.mem z X ↔ V.mem z V.omega ∧ ¬Match V T A f F I z at x
  by_contra h
  obtain ⟨m',y,d'⟩ := V.laws.foundation _
    (nonempty_set ((x n).mpr ⟨n',fun l => h ((e.matches _).mp l)⟩))
  obtain ⟨k,w⟩ := (x _).mp y
  apply w
  apply (e.matches _).mpr
  apply e.step (sub_bound (V.omega_ord.1 _ k))
  intro i j
  apply (e.matches _).mp
  exact Classical.byContradiction fun l => d' _ j ((x _).mpr ⟨V.omega_ord.1 _ k _ j,l⟩)

theorem Frame.real (h : V.mem x (C V)) : Recovers V T A f F I x :=
  e.step (sub_bound ((V.laws.power_spec _ _).mp h))
    (fun _ b => e.digit (((V.laws.power_spec _ _).mp h) _ b))

end IU13B1.Prior
