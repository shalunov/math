import IU13BGapSpine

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


variable {α γ : SyntaxAll.Property}
variable {δ : (N : ZFCModel.{0}) → (Nat → N.obj) → N.obj → Prop}

def Local (α : SyntaxAll.Property) :=
  ∃ φ, ∀ (V : ZFCModel.{0}) H, V.isTrans H → ∀ s, (∀ n, V.mem (s n) H) →
    (Fragment.Sat V H s φ ↔ α V s)

theorem atom (i j : Nat) : Local (fun V s => V.mem (s i) (s j)) :=
  ⟨.mem i j,fun _ _ _ _ _ => Iff.rfl⟩

theorem same (i j : Nat) : Local (fun _ s => s i = s j) :=
  ⟨.eq i j,fun _ _ _ _ _ => Iff.rfl⟩

theorem imply (l : Local α) (r : Local γ) : Local (fun V s => α V s → γ V s) := by
  obtain ⟨p,k⟩ := l
  obtain ⟨q,u⟩ := r
  exact ⟨.imp p q,fun V H t s b => imp_congr (k _ _ t s b) (u _ _ t s b)⟩

theorem negate (l : Local α) : Local (fun V s => ¬α V s) :=
  imply l (show Local (fun _ _ => False) from ⟨.bot,fun _ _ _ _ _ => Iff.rfl⟩)

theorem switch (l : Local α) (eq : ∀ V s, α V s ↔ γ V s) : Local γ := by
  obtain ⟨p,h⟩ := l
  exact ⟨p,fun V H t s b => (h _ _ t _ b).trans (eq _ _)⟩

theorem both (l : Local α) (r : Local γ) : Local (fun V s => α V s ∧ γ V s) :=
  switch (negate (imply l (negate r))) fun _ _ => by tauto

theorem either (l : Local α) (r : Local γ) : Local (fun V s => α V s ∨ γ V s) :=
  switch (imply (negate l) r) fun _ _ => by tauto

theorem iff_local (l : Local α) (r : Local γ) : Local (fun V s => α V s ↔ γ V s) :=
  switch (both (imply l r) (imply r l)) fun _ _ => iff_iff_implies_and_implies.symm

end IU13B1.Gap
