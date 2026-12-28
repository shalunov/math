import IU13BGapRestrict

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


variable {η : V.obj}
variable (z : Generic Ω Z) (g : Generic Ω' G)
    (faith : Rows M z M.carrier A W η = Reading.Trace V A Z)
    (closed : ∀ q i r, V.mem q M.carrier → V.mem q A → V.mem i W →
      Bank13B2.Prefix V q i r → V.mem r M.carrier ∧ V.mem r A)

include faith closed in
theorem across (cuts : V.obj → Prop) (active : ∀ i, cuts i → V.mem i W)
    (cover : ∀ i, V.mem i W → V.mem i m → ∃ c, cuts c ∧ V.mem i c)
    (below : ∀ i, cuts i → V.sub i m) :
    Fit M B₀ g A W β m Z ↔ ∀ i, cuts i → Fit M B₀ g A W β i Z := by
  constructor
  · exact fun h i ci p mp ap ep => h p mp ap (early_mono (below _ ci) ep)
  intro agreements p mp ap ep
  have hit (i) (v : V.mem i W) (s : support V p i) := cover i v (ep i s)
  have k (i) (ci : cuts i) (r) (pr : Bank13B2.Prefix V p i r) :=
    closed p i r mp ap (active _ ci) pr
  have l := sections M z M.carrier A W η p mp ap cuts hit k
  rw [faith] at l
  rw [sections B₀ g M.carrier A W β p mp ap cuts hit k]
  refine Iff.trans ?_ (l.symm.trans ⟨fun h => h.2,fun h => ⟨ap,h⟩⟩)
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro ci
  apply forall_congr'
  intro r
  apply imp_congr_right
  intro pr
  obtain ⟨rp,ra⟩ := k _ ci _ pr
  exact (agreements _ ci _ rp ra (prefix_early pr)).trans
    ⟨fun h => ⟨ra,h⟩,fun h => h.2⟩

end IU13B1.Gap
