import IU13BSkipPrefix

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


theorem refute_iff (p : Grid V π) (rc : Candidate.Reader V D A c f)
    (ma : V.Map a V.omega V.omega)
    (l : ∀ n, V.mem n V.omega → (V.mem n z ↔ V.app a n = V.empty)) :
    (∀ b, V.Map b V.omega V.omega → Refute V V.omega π V.empty V.one V.two A c f x y a b) ↔
      ∀ r, real V r → Inputs V π x y z r → ¬ V.mem r D := by
  constructor
  · intro h r hr i d
    obtain ⟨w,mw,yw⟩ := (rc r hr).mp d
    obtain ⟨b,mb,s⟩ := Candidate.pack p hr mw
    obtain ⟨r',w',n,s',hn,bad⟩ := h b mb
    obtain ⟨rfl,rfl⟩ := Candidate.split_unique p mb s s'
    exact bad ⟨yw _ hn,(display_iff ma l).mp i _ hn⟩
  intro h b mb
  obtain ⟨r,w,s⟩ := Candidate.split p mb
  by_contra bad
  have test (n) (hn : V.mem n V.omega) :
      Columns.Test V A c f V.empty r w n ∧ DisplayAt V π V.empty V.one V.two x y a r n :=
    Classical.byContradiction fun nh => bad ⟨_,_,_,s,hn,nh⟩
  have hr : real V r := (V.laws.power_spec _ _).mpr s.2.1
  exact h _ hr ((display_iff ma l).mpr fun _ hn => (test _ hn).2)
    ((rc _ hr).mpr ⟨_,s.1,fun _ hn => (test _ hn).1⟩)

end IU13B1.Skipped
