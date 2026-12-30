import B2TupleCompare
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

theorem silverFrame.below (h : silverFrame V B 𝒥₀ i κ χ j U O₀ C₀ E₀ S₀) : V.sub κ U :=
  fun _ l => h.segment _ (h.cut.1.1.1 _ h.high _ l)

theorem risingTuple.widen (h : risingTuple V m χ z) (l : V.sub χ κ) : risingTuple V m κ z :=
  ⟨⟨h.1.1,fun _ q => ⟨l _ (h.1.2 _ q).1,(h.1.2 _ q).2⟩⟩,h.2⟩

theorem sameType.ranges (h : silverFrame V B 𝒥₀ i κ χ j U O₀ C₀ E₀ S₀)
    (d : sameType V U C₀ S₀ B i m κ z t₀)
    (mw : V.mem m V.omega) (l : risingTuple V m κ z) (r : risingTuple V m κ t₀)
    (pair : ∀ k, V.mem (s k) U ∧ V.mem (t k) U ∧ allowedAt V B i m κ z t₀ (s k) (t k))
    (φ : Formula) : atRanges V U B m z s φ ↔ atRanges V U B m t₀ t φ := by
  obtain ⟨x,y,A,u,v⟩ := jointInput.prefix mw l.1 r.1 h.below h.mark (sharpFreeBound φ) pair
  obtain ⟨G,P,syn,env,ce,_,se⟩ := h.cut.2
  obtain ⟨c,w,k⟩ := syntaxFor.ranges (𝓖 := G) syn u.index mw h.elementary φ
  have e := d x y u.left u.right u.allowed
  rw [ce,se] at e
  exact (atRanges.prefix φ (fun i j => (v _ j).1)).symm.trans
    ((k _ _ ((env x).mpr u.left) u.first).symm.trans ((e c w).trans
    ((k _ _ ((env y).mpr u.right) u.second).trans
      (atRanges.prefix φ (fun i j => (v _ j).2)))))


end IU13B2.Dyadic.InternalTree.Loom
