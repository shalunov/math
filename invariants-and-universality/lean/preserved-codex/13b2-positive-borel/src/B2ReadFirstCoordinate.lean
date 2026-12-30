import B2IssuedFactor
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

def coordReads (V : ZFCModel.{0}) (X g i : V.obj) :=
  ∀ s, V.mem s X → ∀ y, V.mem y X → graphIn V X g s y → graphIn V X s i y

theorem coordReads.form (V : ZFCModel.{0}) :
    Adm V (fun X v => coordReads V X (v 0) (v 1)) := by
  have a := graphIn_adm V 0 2 3 (by decide) (by decide) (by decide)
  have b := graphIn_adm V 2 1 3 (by decide) (by decide) (by decide)
  refine ((a.imp b).all 3 |>.all 2).congr ?_
  intro X s
  simp (disch := decide) only [coordReads,Function.update_self,Function.update_of_ne]

theorem coordReads.image (e : Elementary V X Y j) (x : V.isTrans X) (y : V.isTrans Y)
    (g : V.mem f X) (k : V.mem i X) (h : ∀ s z, V.atPair f s z → V.atPair s i z)
    (s : V.mem t₁ Y) (z : V.mem t₂ Y) (p : V.atPair (V.app j f) t₁ t₂) :
    V.atPair t₁ (V.app j i) t₂ := by
  have r : coordReads V X f i := fun s' u z' v q =>
    (graphIn_iff x u k v).mpr (h _ _ ((graphIn_iff x g u v).mp q))
  have m := (e.transfer3 (coordReads.form V) g k k).mp r
  exact (graphIn_iff y s (e.1.2 _ k).1 z).mp
    (m _ s _ z ((graphIn_iff y (e.1.2 _ g).1 s z).mpr p))

theorem coordReads.select (c : IU13B1.Large.codes V n κ D) (b : V.sub κ A)
    (h : V.mem i n) :
    ∃ g, V.Map g D A ∧ ∀ s z, V.atPair g s z → V.atPair s i z := by
  obtain ⟨U,u⟩ := V.relate D A (V.env i) (fun s => V.atPair (s 0) (s 2) (s 1)) (by sets16410)
  change V.Rel D A U (fun s z => V.atPair s i z) at u
  obtain ⟨g,m,p⟩ := _root_.IU16410.ZFCModel.select u (fun s l =>
    ⟨_,b _ (((c _).mp l).2 _ h).1,(((c _).mp l).2 _ h).2⟩)
  exact ⟨g,m,fun s z a => (map_at m a) ▸ p s (pair_domain m a).1⟩


end IU13B2.Dyadic.InternalTree.Loom
