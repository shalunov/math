import RelayPath
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

noncomputable def searchRequests : List Formula :=
  [codeOf necessities_code,codeOf ciFiniteSets,digitRequest false,digitRequest true,
    request (ciNode 1 2 3 4 5 6 0),request (ciCell (ciStep 1 0)),
    request (ciTrails 1 2 3 0),request (ciCell (ciAppend 1 0))]

theorem PrefixView.paths [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (sp : splitData V A) (b : ∀ φ ∈ fragmentList, φ ∈ l)
    (j : ∀ φ ∈ searchRequests, φ ∈ l) : PathOps E (readDomain e D G₀) := by
  have h := v.fragment sp b
  have o := v.basis sp b (j _ (by simp [searchRequests]))
  have y := v.columns (fun s => j _ (by cases s <;> simp [searchRequests]))
  have c := v.families sp b (j _ (by simp [searchRequests]))
  refine ⟨⟨o,y,h.product,fun i _ => c _ i,?_,?_⟩,?_,?_⟩
  · intro B X S a f d r x s m n t
    have z := v.accept (ciNode 1 2 3 4 5 6 0) (j _ (by simp [searchRequests]))
    exact z _ r (push E.omega (push X (push S (push a (push f (E.env d))))))
      (in_push _ (in_push _ (in_push _ (in_push _ (in_push _ (fun _ => t) n) m) s) x) h.omega)
  · intro T i
    have z := v.accept (ciCell (ciStep 1 0)) (j _ (by simp [searchRequests]))
    exact cell_cut (J := fun V _ r => InternalTree.Step V (r 1) (r 0)) h i i z (E.env T) (fun _ => i)
  · intro X T L m i a
    have z := v.accept (ciTrails 1 2 3 0) (j _ (by simp [searchRequests]))
    obtain ⟨_,n,t⟩ := z _ m (push E.omega (push T (E.env L)))
      (in_push _ (in_push _ (fun _ => a) i) h.omega)
    exact ⟨_,n,fun _ => (t _).trans (and_congr Iff.rfl trails_exact)⟩
  intro Y i
  have z := v.accept (ciCell (ciAppend 1 0)) (j _ (by simp [searchRequests]))
  exact cell_cut (J := fun V _ r => Append V (r 1) (r 0)) h i i z (E.env Y) (fun _ => i)

end IU13B2.Dyadic.InternalTree.Loom
