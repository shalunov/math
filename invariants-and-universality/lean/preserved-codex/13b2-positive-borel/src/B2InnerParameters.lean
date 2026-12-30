import B2RankRowDifference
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

theorem marked_word (B : V.obj) (nw : V.mem n V.omega) (v : V.Map w n ξ)
    (c : V.Product V.omega χ ξ) (r : V.sub χ κ) (o : V.Ordinal κ) :
    sharpLiteralConstructible V B w := by
  refine sharp_marked_internal_finite_maps V B ξ n nw _ v ?_
  intro i y d
  obtain ⟨k,t,h,l,rfl⟩ := (c _).mp (pair_domain v d).2
  exact sharp_marked_ordered (sharp_literal_constructible_all_ordinals V B (ord_mem V.omega_ord h))
    (sharp_literal_constructible_all_ordinals V B (ord_mem o (r _ l)))

theorem marked_alphabet (B : V.obj) (o : V.Ordinal κ) (c : V.Product V.omega κ γ) :
    sharpLiteralConstructible V B γ := by
  obtain ⟨X,t,r⟩ := sharp_marked_actual_product
    (sharp_literal_constructible_all_ordinals V B V.omega_ord)
    (sharp_literal_constructible_all_ordinals V B o)
  exact (show X = γ from V.laws.ext _ _ (fun a => (r a).trans (c a).symm)) ▸ t

theorem rawRankRow.inside (pc : sharpLiteralConstructible V B M.carrier)
    (lc : sharpLiteralConstructible V B M.edges) (u : O.valid r₁) (v : O.valid r₂)
    (gc : sharpLiteralConstructible V B γ) (tc : sharpLiteralConstructible V B T)
    (bc : sharpLiteralConstructible V B b) (wc : sharpLiteralConstructible V B w) :
    ∀ n, sharpLiteralConstructible V B (rawRankRow M γ T b r₁ r₂ w n) := by
  have t {z} (e : sharpLiteralConstructible V B z) :
      sharpLiteralConstructible V B (twiceUnion V z) := sharp_marked_union (sharp_marked_union e)
  have j := t tc
  have k := t j
  have l := t k
  have a : sharpLiteralConstructible V B (readBank V T w) :=
    sharp_marked_union (sharp_marked_pair l (sharp_marked_pair wc wc))
  have d := sharp_literal_constructible_transitive V B _ _ pc ((M.valid _).mpr v)
  have r := sharp_literal_constructible_all_ordinals V B V.omega_ord
  have e := sharp_literal_constructible_transitive V B _ _ r V.laws.infinity.1.1
  apply sharpMarkedFrame_in M pc lc u
  exact rowIn.push d (rowIn.push r (rowIn.push gc (rowIn.push tc (rowIn.push j
    (rowIn.push k (rowIn.push l (rowIn.push e (rowIn.push bc (rowIn.push a
      (rowIn.push e (fun _ => wc)))))))))))


end IU13B2.Dyadic.InternalTree.Loom
