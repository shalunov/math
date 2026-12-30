import B2IncidenceRank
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

variable {a' : actualAlphabet V δ} {G' D' T' U' γ' : N₀.obj}

theorem stableOffers.section_iff (h : stableOffers V R F P I d) (j : choiceRun V R F P I d)
    (b : V.Map F V.omega D) (l : levelTree V γ (sectionLevels V T x y)) :
    (∃ K H L, finiteChallenge V γ (sectionLevels V T x y) R F P I d K H L) ↔
      ¬ordinalProjection V γ T x y := by
  constructor
  · rintro ⟨K,H,L,c⟩ a
    exact c.avoid j b (sectionLevels.passes.mpr a)
  intro n
  by_cases z : ∃ w, wordAt V γ (sectionLevels V T x y) V.empty w
  · obtain ⟨w,t⟩ := z
    obtain ⟨α,f,A,θ,_,m,v,g⟩ := admitsHeight.obtain l n t.1 t.2.2
    obtain ⟨K,L,r⟩ := rankIncidence.make m D
    refine ⟨K,_,L,rankIncidence.challenge m r l ⟨_,(sectionLevels.read _ _ _ _).1⟩ ?_ ?_ h j.indices b⟩
    · intro a c
      rw [(rootWord.empty c).trans (rootWord.empty t).symm]
      exact (pair_domain m v).1
    intro i a u c e q
    have link := (linkedAt.level (V := V) (γ := γ) (T := T) (x := x) (y := y)).mpr
      ⟨i,_,c,e,at_top _ _,q⟩
    obtain ⟨_,_,wa,wu,d₀⟩ := g _ _ link
    rw [map_at m wa,map_at m wu]
    exact ⟨(pair_domain m wu).1,d₀⟩
  refine ⟨V.empty,V.empty,V.empty,⟨_,(sectionLevels.read _ _ _ _).1⟩,l,?_,?_,?_⟩
  · exact fun w v => (z ⟨w,v⟩).elim
  · exact fun _ _ _ _ _ _ a => (V.laws.empty_spec _ a).elim
  exact fun _ _ _ _ _ _ _ _ _ a => (V.laws.empty_spec _ a).elim

theorem issuerRun.challenge_iff {P' I' : a'.ext.obj} (r : issuerRun a' d R P' I')
    (m : moveSystem a' H κ θ d R) {γ' T' x' y' : a'.ext.obj}
    (l : levelTree a'.ext γ' (sectionLevels a'.ext T' x' y')) :
    (∃ K H L, finiteChallenge a'.ext γ' (sectionLevels a'.ext T' x' y')
      (a'.emb.j R) a'.F P' I' (a'.emb.j d) K H L) ↔
      ¬ordinalProjection a'.ext γ' T' x' y' :=
  (r.stable_all m).section_iff (show risingPlay _ _ _ _ _ _ _ from r).choices a'.table.1 l

end IU13B2.Dyadic.InternalTree.Loom
