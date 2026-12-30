import B2InnerStock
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

def coverParams (V : ZFCModel.{0}) (γ T x y A θ : V.obj) : Nat → V.obj :=
  push V.omega (push γ (push T (push (twiceUnion V T)
    (push (twiceUnion V (twiceUnion V T)) (push (entryBank V T)
      (push x (push y (push A (V.env θ)))))))))

theorem SharpActualInnerZF.cover_params (h : SharpActualInnerZF V ℐ)
    (g₀ : ℐ γ) (t₀ : ℐ T) (u : ℐ x) (v : ℐ y) (a : ℐ A) (o : ℐ θ) :
    ∀ i, ℐ (coverParams V γ T x y A θ i) :=
  rowIn.push (h.ordinals V.omega V.omega_ord) (rowIn.push g₀ (rowIn.push t₀
    (rowIn.push (h.twice t₀) (rowIn.push (h.twice (h.twice t₀))
      (rowIn.push (h.twice (h.twice (h.twice t₀))) (rowIn.push u
        (rowIn.push v (rowIn.push a (fun _ => o)))))))))

def coverLanguage : Formula := (coverCode 1 2 3 4 5 6 7 8 9 10 0).compile

theorem SharpActualInnerZF.cover_truth (h : SharpActualInnerZF V ℐ)
    (g₀ : ℐ γ) (t₀ : ℐ T) (u : ℐ x) (v : ℐ y) (a : ℐ A) (o : ℐ θ) (e : ℐ G) :
    sharpClassSat V.mem ℐ (push G (coverParams V γ T x y A θ)) coverLanguage ↔
      heightCover V γ T x y A θ G := by
  let s := push G (coverParams V γ T x y A θ)
  exact ((coverCode 1 2 3 4 5 6 7 8 9 10 0).absolute ℐ h.transitive s
    (rowIn.push e (h.cover_params g₀ t₀ u v a o))).trans
      (coverCode.sat (V := V) s 1 2 3 4 5 6 7 8 9 10 0 rfl rfl rfl rfl)

theorem SharpActualInnerZF.covers (h : SharpActualInnerZF V ℐ)
    (g₀ : ℐ γ) (t₀ : ℐ T) (u : ℐ x) (v : ℐ y) (a : ℐ A) (o : ℐ θ) (j : ℐ Y) :
    ∃ C, ℐ C ∧ ∀ G, V.mem G C ↔ ℐ G ∧ V.sub G Y ∧ heightCover V γ T x y A θ G := by
  obtain ⟨D,i,d⟩ := h.power _ j
  obtain ⟨C,k,p⟩ := h.sep _ i _ (h.cover_params g₀ t₀ u v a o) coverLanguage
  refine ⟨C,k,?_⟩
  intro G
  rw [p,d,and_assoc]
  exact and_congr_right (fun e => and_congr Iff.rfl (h.cover_truth g₀ t₀ u v a o e))


end IU13B2.Dyadic.InternalTree.Loom
