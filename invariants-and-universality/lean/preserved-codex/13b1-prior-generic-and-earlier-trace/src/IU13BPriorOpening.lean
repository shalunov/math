import IU13BPriorTrim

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


theorem opening (z : Generic Ω Z) (wd : Verdict M z a) (clip₀ : Trim M a)
    (read : ∀ x, V.mem x M.carrier → early V x (V.succ a) →
      (x ∈ Z ↔ ∀ u, V.atPair x a u → interpret V I u ∈ G))
    (mp : V.mem q M.carrier) (slot : V.atPair q a u)
    (vote₀ : Vote M z a u (q ∈ Z)) :
    interpret V I u ∈ G ↔ q ∈ Z := by
  obtain ⟨y,m,h,r,f'⟩ := clip₀ q u mp slot
  obtain ⟨yes,no⟩ := wd _ m
  obtain ⟨F,ini⟩ := initial (extension M z) (filterObj M z) ((checkInclusion M z).j a)
  have b := (vote₀ _ ini).2
  constructor
  · intro t
    have g := (read _ m h).mpr (fun v s => f' _ s ▸ t)
    exact b.mp (((yes g _ _ r _ ini).2).mpr trivial)
  intro n
  have yz : y ∈ Z := by
    by_contra ne
    obtain ⟨i,v,w,k,t⟩ := no ne
    obtain rfl := ((V.mem_succ _ _).mp (h _ ⟨_,w⟩)).resolve_left k
    obtain rfl := f' _ w
    exact (t _ ini).2.mp (b.mpr n)
  exact (read _ m h).mp yz _ r

end IU13B1.Prior
