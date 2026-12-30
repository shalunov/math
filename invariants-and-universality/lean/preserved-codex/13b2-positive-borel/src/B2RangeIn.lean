import B2TupleAdjoin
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

theorem silverFrame.image (h : silverFrame V B 𝒥₀ i κ χ j U O₀ C₀ E₀ S₀)
    (mw : V.mem m V.omega) (l : V.Map z m κ) (empty : V.mem V.empty U) :
    ∃ Y, V.mem Y U ∧ ∀ v, V.mem v Y ↔ ∃ r, V.mem r m ∧ V.atPair z r v := by
  have t : ∀ n, V.mem n V.omega → V.sub n m →
      ∃ Y, V.mem Y U ∧ ∀ v, V.mem v Y ↔ ∃ r, V.mem r n ∧ V.atPair z r v := by
    refine V.induct (push m (push U (V.env z)))
      (fun s => V.sub (s 0) (s 1) → ∃ Y, V.mem Y (s 2) ∧ ∀ v,
        V.mem v Y ↔ ∃ r, V.mem r (s 0) ∧ V.atPair (s 3) r v) (by sets16410) ?_ ?_
    · exact fun _ => ⟨_,empty,fun v => ⟨fun g => (V.laws.empty_spec _ g).elim,
        fun ⟨_,g,_⟩ => (V.laws.empty_spec _ g).elim⟩⟩
    intro n _ ih sub
    simp only [push] at ih sub ⊢
    obtain ⟨Y,ys,d⟩ := ih (fun u a => sub _ ((V.mem_succ _ _).mpr (.inl a)))
    have c := l.2 _ (sub _ ((V.mem_succ _ _).mpr (.inr rfl)))
    refine ⟨_,inside_adjoin h.elementary ys (h.below _ c.1),?_⟩
    intro v
    rw [V.adjoin_iff,d]
    constructor
    · rintro (⟨r,u,w⟩|rfl)
      · exact ⟨r,(V.mem_succ _ _).mpr (.inl u),w⟩
      exact ⟨_,(V.mem_succ _ _).mpr (.inr rfl),c.2⟩
    rintro ⟨r,u,w⟩
    rcases (V.mem_succ _ _).mp u with e|rfl
    · exact .inl ⟨r,e,w⟩
    exact .inr (map_at l w).symm
  exact t m mw (fun _ a => a)

theorem silverFrame.word (h : silverFrame V B 𝒥₀ i κ χ j U O₀ C₀ E₀ S₀)
    (mw : V.mem m V.omega) (l : V.Map z m κ) :
    sharpLiteralConstructible V B z :=
  sharp_marked_internal_finite_maps V B κ m mw z l
    (fun _ _ p => h.elementary.1 _ (h.below _ (pair_domain l p).2))


end IU13B2.Dyadic.InternalTree.Loom
