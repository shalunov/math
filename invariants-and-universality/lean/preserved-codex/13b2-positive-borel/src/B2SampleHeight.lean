import B2GroundSample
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

def sampledHeight (M : Presentation O) (γ T a b H f α : V.obj) :=
  ∃ q i w, V.mem q H ∧ V.mem i V.omega ∧ V.Map w i γ ∧ V.sub w f ∧
    settles M γ T a b q w α

theorem sampledHeight.minimum [Countable V.obj] (u : testFamily M p Y b H)
    (h : sampledHeight M γ T a b H f α) :
    ∃ β, sampledHeight M γ T a b H f β ∧
      ∀ ξ, V.mem ξ β → ¬sampledHeight M γ T a b H f ξ := by
  obtain ⟨W,c⟩ := V.cut (V.succ α) (push H (push V.omega (push γ (push f
    (push M.carrier (push M.edges (push (oldLabel M V.omega) (push (oldLabel M γ)
    (push (oldLabel M T) (push a (V.env b)))))))))))
    (fun s => ∃ q i w, V.mem q (s 1) ∧ V.mem i (s 2) ∧ V.Map w i (s 3) ∧ V.sub w (s 4) ∧
      settlesAt V (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 11) q w (s 0))
    (by
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.both (ZFCModel.D.atom _ _ _)
      apply ZFCModel.D.both (ZFCModel.D.atom _ _ _)
      apply ZFCModel.D.both
      · sets16410
      apply ZFCModel.D.both
      · sets16410
      apply settlesAt.definable)
  change ∀ z, V.mem z W ↔ V.mem z (V.succ α) ∧ sampledHeight M γ T a b H f z at c
  obtain ⟨z,k,t⟩ := V.laws.foundation _ (nonempty_set ((c α).mpr
    ⟨(V.mem_succ _ _).mpr (.inr rfl),h⟩))
  obtain ⟨r,d⟩ := (c _).mp k
  refine ⟨z,d,fun ξ e m => t _ e ((c _).mpr ⟨?_,m⟩)⟩
  exact (ordinal_succ_native (show V.Ordinal α from by
    obtain ⟨q,i,w,r₁,_,_,_,v⟩ := h
    obtain ⟨_,g,l⟩ := generate O (u.valid _ r₁)
    have o := ((settles.truth M g).mpr ⟨_,l,v⟩).1.ord
    obtain ⟨β,t₀,z₀⟩ := sharp_original_no_new_ordinals M g _ o
    exact (checkInclusion M g).inj _ _ z₀ ▸ t₀)).1 _ r _ e


end IU13B2.Dyadic.InternalTree.Loom
