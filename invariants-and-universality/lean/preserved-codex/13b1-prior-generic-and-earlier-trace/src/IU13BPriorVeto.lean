import IU13BPriorContrary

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

open IU13B1.Bound
variable {yes : Bool}

theorem veto [Countable V.obj] (M : Presentation Ω) (hx : real V x) (ph : Pairing V h)
    (z : Spells M K σ) (rj : Rejects M h x p σ yes) :
    ∃ (ls : List Formula) (params : List V.obj),
      ∀ {H A U f l₀}, Fragment.Collapse V H A U f l₀ → V.isTrans H →
      (∀ φ ∈ ls, φ ∈ l₀) → (∀ a ∈ params, V.mem a A) →
      V.mem M.carrier A → V.mem M.edges A → V.mem p A → V.mem K A →
      Contrary M h x p K yes U f := by
  obtain ⟨ν,d⟩ := tape M K
  have r : Rejects M h x p ν yes := by
    intro G g k
    have q := rj g k
    dsimp only at q ⊢
    unfold Admits at q ⊢
    rw [tape_eq M d z g]
    exact q
  have m {G} (g : Generic Ω G) : real (extension M g) (g.name ν) := by
    rw [tape_eq M d z g]
    exact (z g).1
  obtain ⟨φ,ψ,T,R,w⟩ := hearing M hx ph m r
  obtain ⟨ζ,D,k⟩ := fold_tape M d
  let args := T :: R :: D :: ν :: V.power M.carrier ::
    (tagged V h x ++ (tagged V h x).map (tagName M))
  refine ⟨[φ,ψ,ζ],args,?_⟩
  intro H A U f l₀ c u l a old edge pa ka
  have inc (s) (i : s ∈ tagged V h x) : V.mem s A := a _ (by simp [args,i])
  have labels' (s) (i : s ∈ tagged V h x) : V.mem (tagName M s) A :=
    a _ (by simp [args,show tagName M s ∈ (tagged V h x).map (tagName M) from
      List.mem_map.mpr ⟨s,i,rfl⟩])
  exact contrary (w c u (a _ (by simp [args])) (a _ (by simp [args]))
    (l _ (by simp)) (l _ (by simp)) old edge (a _ (by simp [args])) pa (a _ (by simp [args]))
    inc labels') (k c u (a _ (by simp [args])) (l _ (by simp)) old ka (a _ (by simp [args])))

end IU13B1.Prior
