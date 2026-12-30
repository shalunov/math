import B2ThresholdNames
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

theorem namedThreshold.correct (h : namedThreshold M B γ T a b θ w s)
    (pc : sharpLiteralConstructible V B M.carrier)
    (lc : sharpLiteralConstructible V B M.edges) (o : V.Ordinal θ)
    (g : Generic O S) {α₀ : (extension M g).obj}
    (l : leastHeight (extension M g) (extension M g).omega (check M g γ) (check M g T)
      (g.name a) (g.name b) (check M g w) α₀) :
    Seen S (sharpMarkedForces O B s thresholdLanguage) ↔
      (extension M g).mem α₀ (check M g θ) := by
  let E := extension M g
  let j := checkInclusion M g
  let I := sharpMarkedGenericImage M g B
  have z := sharp_marked_name_image_ZF M g pc lc
  have t : ∀ n, I ((g.name ∘ s) n) := fun n => ⟨s n,h.1 n,rfl⟩
  rw [←sharp_marked_actual_ordinary_truth M g pc lc _ _ h.1]
  have r := h.2 g
  rw [r] at t
  refine Iff.trans (Iff.of_eq (congrArg (fun v => sharpClassSat E.mem I v thresholdLanguage) r)) ?_
  obtain ⟨d,k⟩ := readBank.ambient V T w
  have d' := old_subset j d
  change E.sub (check M g (entryBank V T)) _ at d'
  rw [check_bank] at d'
  have y : check M g (entryBank V T) =
      twiceUnion E (check M g (twiceUnion V (twiceUnion V T))) := check_twice M g _
  exact (z.threshold_sat t j.natural (check_twice M g T) (check_twice M g _) y).trans
    (z.threshold (t 1) (t 2) (t 6) (t 7) (t 8) d' ((j.mem _ _).mpr k) (ord_image j o) l)

theorem namedThreshold.actual (h : namedThreshold M B γ T a b θ w s)
    (pc : sharpLiteralConstructible V B M.carrier)
    (lc : sharpLiteralConstructible V B M.edges) (o : V.Ordinal θ)
    (g : Generic O S) (l : leastHeight (extension M g) (extension M g).omega (check M g γ)
      (check M g T) (g.name a) (g.name b) (check M g w) (check M g α)) :
    (∃ p ∈ S, sharpSat V B (sharpForceFrame M p s) (sharpForceSyntax thresholdLanguage)) ↔
      V.mem α θ := by
  refine Iff.trans ?_ ((h.correct pc lc o g l).trans ((checkInclusion M g).mem α θ))
  exact exists_congr fun p => and_congr_right fun v =>
    sharp_sat_force_compile M pc lc _ _ h.1 p (g.valid _ v)


end IU13B2.Dyadic.InternalTree.Loom
