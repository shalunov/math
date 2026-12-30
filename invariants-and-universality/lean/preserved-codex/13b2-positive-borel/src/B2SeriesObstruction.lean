import B2FixedCritical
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

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

variable {V₀ E₁ E₂ o c' : V.obj}

variable {a' : actualAlphabet V δ}

variable {P' I' : a'.ext.obj}

open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {O' C' S' : V.obj}

variable {G' Q' U' n' i' u'' v'' : a'.ext.obj}

variable {T' : a'.ext.obj}

theorem issuedSeries.no_copy (t : issuedSeries a' H κ θ d R A x P' I' G' Q' T')
    (Y C : a'.ext.obj) : ¬seriesCopy a' H κ θ T' G' Y C := by
  rintro ⟨⟨_,c⟩,el,sq⟩
  apply no_decreasing_entry (κ := a'.emb.j κ) (Q := Y) c
  · intro n l
    obtain ⟨i,B,y,_,v,r⟩ := t.row l
    exact ((el _ _ _ _ l r).1.2 _ ((a'.emb.mem _ _).mpr v.critical))
  intro n l z b
  obtain ⟨i,B,y,_,v,r⟩ := t.row l
  obtain ⟨i₂,iw,_,ℓ,R',Y',j',m,_,e,u,p⟩ := t.read l v r
  have arr := el _ _ _ _ l r
  have next := el _ _ _ _ (a'.ext.laws.infinity.1.2 _ l) u
  have k := (a'.emb.mem _ _).mpr p.next.critical
  have h := (a'.emb.mem _ _).mpr (m.step.1.2 _ v.critical).1
  have w := (next.mem_iff k h).mpr ((a'.emb.mem _ _).mpr p.moves)
  rw [sq _ _ _ _ _ _ _ _ _ m l r u ((t.tables.read _ iw).trans e) _ v.critical,map_at arr.1 b] at w
  exact w


end IU13B2.Dyadic.InternalTree.Loom
