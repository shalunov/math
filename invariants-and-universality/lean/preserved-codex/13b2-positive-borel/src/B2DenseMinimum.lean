import B2DenseHeight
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

theorem denseHeight.ord [Countable V.obj] (d : denseHeight M γ T a b p w α)
    (v : O.valid p) : V.Ordinal α := by
  obtain ⟨q,l,h⟩ := d.read (q := p) ⟨v,v,O.refl _ v⟩
  obtain ⟨_,g,t⟩ := generate O l.1
  have o := ((settles.truth M g).mpr ⟨_,t,h⟩).1.ord
  obtain ⟨β,c,e⟩ := sharp_original_no_new_ordinals M g _ o
  exact (checkInclusion M g).inj _ _ e ▸ c

def denseSample (M : Presentation O) (γ T a b H f α : V.obj) :=
  ∃ i w q, V.mem i V.omega ∧ V.Map w i γ ∧ V.sub w f ∧ V.mem q H ∧
    denseHeight M γ T a b q w α

theorem denseSample.lowest [Countable V.obj] (u : testFamily M p Y b H)
    (h : denseSample M γ T a b H f α) :
    ∃ β, denseSample M γ T a b H f β ∧ ∀ ξ, V.mem ξ β → ¬ denseSample M γ T a b H f ξ := by
  obtain ⟨W,c⟩ := V.cut (V.succ α) (push V.omega (push γ (push f (push H
    (push M.carrier (push M.edges (push (oldLabel M V.omega) (push (oldLabel M γ)
    (push (oldLabel M T) (push a (V.env b)))))))))))
    (fun s => ∃ i w q, V.mem i (s 1) ∧ V.Map w i (s 2) ∧ V.sub w (s 3) ∧ V.mem q (s 4) ∧
      denseHeightAt V (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 11) q w (s 0))
    (by
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.both (ZFCModel.D.atom _ _ _)
      apply ZFCModel.D.both
      · sets16410
      apply ZFCModel.D.both
      · sets16410
      apply ZFCModel.D.both (ZFCModel.D.atom _ _ _)
      exact denseHeightAt.definable 8 9 10 11 12 13 14 0 1 3)
  change ∀ ξ, V.mem ξ W ↔ V.mem ξ (V.succ α) ∧ denseSample M γ T a b H f ξ at c
  obtain ⟨i,w,q,_,_,_,j,r⟩ := h
  have o := ordinal_succ_native (r.ord (u.valid _ j))
  have e := (c α).mpr ⟨(V.mem_succ _ _).mpr (.inr rfl),⟨i,w,q,by assumption,by assumption,
    by assumption,j,r⟩⟩
  obtain ⟨z,a₀,k⟩ := V.laws.foundation _ (nonempty_set e)
  obtain ⟨l,b₀⟩ := (c z).mp a₀
  exact ⟨z,b₀,fun t p' s' => k _ p' ((c t).mpr ⟨o.1 _ l _ p',s'⟩)⟩


end IU13B2.Dyadic.InternalTree.Loom
