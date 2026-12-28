import IU13BSkipRegister

namespace IU13B1.Skipped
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

open IU13B1.Gap

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

open IU13B1.HullDecisions IU13B1.Motion
variable {A₀ : Stock V} {C' a' p' q' : V.obj}

open IU13B.ModelBT.Wadge.Rank
variable {A₂ B₂ C₂ D₂ X₂ Y₂ t₂ U₂ P₂ L₂ T₂ : W'.obj} {e : Inclusion V W'}

variable {g : V.obj}

variable {Γ Δ : Type} {ρ₀ : Γ → Nat → V.obj}
variable {U₀ V₀ W₀ : Γ → V.obj → Prop} {I₀ J₁ K₀ : Γ → V.obj}

theorem initial_register (V : ZFCModel.{0}) :
    ∃ F, Register V F ∧ ∀ r, real V r → F r = r := by
  have a (r : V.obj) : ∃ z, ∀ n, V.mem n z ↔ V.mem n V.omega ∧ V.mem n r :=
    V.cut V.omega (V.env r) (fun s => V.mem (s 0) (s 1)) (by int16410)
  choose F m using a
  refine ⟨F,⟨fun r => (V.laws.power_spec _ _).mpr (fun _ e => ((m r _).mp e).1),?_⟩,?_⟩
  · intro Γ ρ I i
    have b : ScanTest V ρ (fun u r => V.mem (I u) r) := by
      refine ⟨?_,fun _ => I,.mem 1 0,fun _ => i,fun _ _ => Iff.rfl⟩
      intro u
      have h := event_hit (V := V) (fun n => n = I u)
        (V.cut V.omega (V.env (I u)) (fun s => s 0 = s 1) (by int16410))
      exact h.agree fun r _ => ⟨fun ⟨_,d,e⟩ => (congrArg (fun n => V.mem n r) e).mp d,fun d => ⟨_,d,rfl⟩⟩
    exact ((ScanTest.atom i (Label.fixed V.omega)).both b).iff_of fun u r => (m _ _).symm
  intro r hr
  exact V.laws.ext _ _ fun n => (m _ _).trans
    ⟨And.right,fun h => ⟨(V.laws.power_spec _ _).mp hr _ h,h⟩⟩

theorem Register.read {F : V.obj → V.obj} (v : Register V F) (π i : V.obj) :
    ∃ A, Register V A ∧ ∀ r n, V.mem n (A r) ↔ V.mem n V.omega ∧ Bit V π (F r) i n := by
  have a (r : V.obj) : ∃ z, ∀ n, V.mem n z ↔ V.mem n V.omega ∧ Bit V π (F r) i n :=
    V.cut V.omega (push π (push (F r) (V.env i)))
      (fun s => Bit V (s 1) (s 2) (s 3) (s 0)) (by unfold Bit Address; int16410)
  choose A m using a
  refine ⟨A,⟨fun r => (V.laws.power_spec _ _).mpr (fun _ e => ((m r _).mp e).1),?_⟩,m⟩
  intro Γ ρ I h
  exact ((ScanTest.atom h (Label.fixed V.omega)).both
    (v.bit π (Label.fixed i) h)).iff_of fun u r => (m _ _).symm

theorem Register.all {F : V.obj → V.obj} {P : Γ → V.obj → V.obj → Prop} (v : Register V F)
    (a : ScanTest V (moreRow (V := V) ρ₀) (fun u r => P u.2 r u.1)) :
    ScanTest V ρ₀ (fun u r => ∀ i, V.mem i (F r) → P u r i) := by
  refine (ScanTest.all (P := fun u r i => V.mem i (F r) → P u r i)
    ((v.2 (Label.top _)).imp a)).iff_of fun u r =>
    ⟨fun h i m => h i ((V.laws.power_spec _ _).mp (v.1 r) _ m) m,fun h i _ => h i⟩

theorem Register.some {F : V.obj → V.obj} {P : Γ → V.obj → V.obj → Prop} (v : Register V F)
    (a : ScanTest V (moreRow (V := V) ρ₀) (fun u r => P u.2 r u.1)) :
    ScanTest V ρ₀ (fun u r => ∃ i, V.mem i (F r) ∧ P u r i) :=
  (v.all (P := fun u r i => ¬ P u r i) a.neg).neg.iff_of fun _ _ => by simp

end IU13B1.Skipped
