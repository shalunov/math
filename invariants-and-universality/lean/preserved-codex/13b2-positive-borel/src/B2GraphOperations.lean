import B2GraphFixed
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

variable {C : V.obj} {𝓖 : SharpTruthFrame V U B}

variable {ℛ₀ : V.obj → V.obj → Prop} {l l' : Nat}

theorem fixedAt.product (a : fixedAt V B ℛ₀ l X) (b : fixedAt V B ℛ₀ l Y)
    (p : V.Product X Y Z) : fixedAt V B ℛ₀ (l+1) Z := by
  obtain ⟨W,q,r⟩ := sharp_marked_actual_product a.1 b.1
  have e := V.laws.ext Z W fun i => (p i).trans (r i).symm
  refine fixedAt.collect (d := sharpBProduct.compile) (s := push X (V.env Y))
    (e.symm ▸ q) (a.cons (fun _ => b)) ?_
  intro z w
  have v := rowIn.push w (rowIn.push a.1 (s := V.env Y) (fun _ => b.1))
  exact (p z).trans ((sharp_sat_bounded _ _ v).trans (sharp_bproduct_sat _ _ _)).symm

theorem fixedAt.power (h : fixedAt V B ℛ₀ l X) :
    ∃ C, fixedAt V B ℛ₀ (l+1) C ∧
      ∀ y, V.mem y C ↔ sharpLiteralConstructible V B y ∧ V.sub y X := by
  obtain ⟨C,m,u⟩ := sharp_marked_internal_power h.1
  refine ⟨C,fixedAt.collect (s := V.env X) (d := (sharpBSub 0 1).compile) m (fun _ => h) ?_,u⟩
  intro z w
  rw [u,and_iff_right w,sharp_sat_bounded _ _ (rowIn.push (s := V.env X) w (fun _ => h.1))]
  rfl

theorem fixedAt.union (h : fixedAt V B ℛ₀ l X) :
    fixedAt V B ℛ₀ (l+1) (V.sUnion X) := by
  refine fixedAt.collect (s := V.env X) (d := (SharpBoundedFormula.someMem 1 (.mem 1 0)).compile)
    (sharp_marked_union h.1) (fun _ => h) ?_
  intro z w
  rw [V.laws.union_spec,sharp_sat_bounded _ _ (rowIn.push (s := V.env X) w (fun _ => h.1)),
    SharpBoundedFormula.sat_someMem]
  rfl

theorem fixedAt.twice (h : fixedAt V B ℛ₀ l X) : fixedAt V B ℛ₀ (l+2) (twiceUnion V X) :=
  h.union.union


end IU13B2.Dyadic.InternalTree.Loom
