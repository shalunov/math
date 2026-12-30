import B2GraphStock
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

theorem rankTree.fixed (o : V.Ordinal κ) (cp : fixedAt V B ℛ₀ 6 π)
    (cK : fixedAt V B ℛ₀ 6 K) (cJ : fixedAt V B ℛ₀ 6 J)
    (mo : fixedAt V B ℛ₀ 0 V.omega) (me : fixedAt V B ℛ₀ 0 V.empty)
    (ml : fixedAt V B ℛ₀ 0 V.one) (ck : fixedAt V B ℛ₀ 0 κ)
    (h : stripLetters V κ γ A D) (t : rankTree V π γ κ K J A D T) :
    fixedAt V B ℛ₀ 11 T := by
  obtain ⟨cg,ca,cd⟩ := h.fixed ck mo ml o
  obtain ⟨C,F,H,Y,X,k,cc,cf,ch,cy,cx⟩ := levelStock.fixed ck mo h.product
  let π' := twiceUnion V π
  let K' := twiceUnion V K
  let K'' := twiceUnion V K'
  let s := push V.omega (push V.empty (push V.one (push π (push γ (push κ (push K (push J (push A (push D (push π' (push K' (push K'' (push C (push F (push H (push Y (V.env X)))))))))))))))))
  have sc : ∀ i, fixedAt V B ℛ₀ 10 (s i) :=
    (mo.grow (by decide : _ ≤ 10)).cons (
    (me.grow (by decide : _ ≤ 10)).cons (
    (ml.grow (by decide : _ ≤ 10)).cons (
    (cp.grow (by decide : _ ≤ 10)).cons (
    (cg.grow (by decide : _ ≤ 10)).cons (
    (ck.grow (by decide : _ ≤ 10)).cons (
    (cK.grow (by decide : _ ≤ 10)).cons (
    (cJ.grow (by decide : _ ≤ 10)).cons (
    (ca.grow (by decide : _ ≤ 10)).cons (
    (cd.grow (by decide : _ ≤ 10)).cons (
    (cp.twice.grow (by decide : _ ≤ 10)).cons (
    (cK.twice.grow (by decide : _ ≤ 10)).cons (
    (cK.twice.twice.grow (by decide : _ ≤ 10)).cons (
    (cc.grow (by decide : _ ≤ 10)).cons (
    (cf.grow (by decide : _ ≤ 10)).cons (
    (ch.grow (by decide : _ ≤ 10)).cons (
    (cy.grow (by decide : _ ≤ 10)).cons (fun _ => cx.grow (by decide))))))))))))))))))
  refine fixedAt.collect (d := rankMask.compile) (t.inside o cp.1 cK.1 cJ.1 h) sc ?_
  intro z l
  have eq := rankMask.sat (V := V) (push z s) rfl rfl rfl rfl k
  exact (t z).trans ((sharp_sat_bounded _ rankMask
    (rowIn.push l (s := s) (fun n => (sc n).1))).trans eq).symm


end IU13B2.Dyadic.InternalTree.Loom
