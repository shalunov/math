import B2Spread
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

theorem rankColor.unique (l : rankColor M γ T a b w D) (k : rankColor M γ T a b w A) :
    D = A := V.laws.ext _ _ (fun q => (l q).trans (k q).symm)

theorem rankColor.map (M : Presentation O) (γ T a b W : V.obj) :
    ∃ f, V.Map f W (V.power M.carrier) ∧
      ∀ w, V.mem w W → rankColor M γ T a b w (V.app f w) := by
  obtain ⟨R,l⟩ := V.relate W (V.power M.carrier)
    (push M.carrier (push M.edges (push (oldLabel M V.omega) (push (oldLabel M γ)
      (push (oldLabel M T) (push a (V.env b)))))))
    (fun s => ∀ q, V.mem q (s 1) ↔ V.mem q (s 2) ∧
      ∃ α, settlesAt V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) q (s 0) α)
    (by
      apply ZFCModel.D.every
      apply ZFCModel.D.iff
      · apply ZFCModel.D.atom
      apply ZFCModel.D.both (ZFCModel.D.atom _ _ _)
      apply ZFCModel.D.some
      apply settlesAt.definable)
  change V.Rel W (V.power M.carrier) R (fun w D => ∀ q, V.mem q D ↔
    V.mem q M.carrier ∧ ∃ α, settles M γ T a b q w α) at l
  simp only [M.valid] at l
  exact select l (fun w _ => by
    obtain ⟨D,h⟩ := rankColor.make M γ T a b w
    exact ⟨D,(V.laws.power_spec _ _).mpr (fun q t => (M.valid _).mpr ((h q).mp t).1),h⟩)

theorem stripWords.count (c : Count V X) :
    ∃ W, Count V W ∧ ∀ w n, V.mem n V.omega → V.Map w n X → V.mem w W := by
  obtain ⟨A,r⟩ := V.cartesian V.omega X
  obtain ⟨W,t⟩ := V.cut (V.power A) (push V.omega (V.env X))
    (fun s => ∃ n, V.mem n (s 1) ∧ V.Map (s 0) n (s 2)) (by sets16410)
  refine ⟨W,finite_subsets (StemCode.count_product r (sub_bound (fun _ h => h)) c) ?_,?_⟩
  · intro w u
    obtain ⟨p₁,n,k,m⟩ := (t _).mp u
    exact ⟨(V.laws.power_spec _ _).mp p₁,finite_map k m⟩
  exact fun w n k m => (t _).mpr ⟨finiteWord.bound r k m,n,k,m⟩

end IU13B2.Dyadic.InternalTree.Loom
