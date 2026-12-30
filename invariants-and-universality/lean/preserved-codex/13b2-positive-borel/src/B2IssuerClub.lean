import B2MoveStrength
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

def ampleIssuer (V : ZFCModel.{0}) (δ H θ κ : V.obj) :=
  V.mem κ δ ∧ V.mem V.omega κ ∧
  ∀ ℓ, V.mem ℓ δ → V.mem κ ℓ → ∃ R Y j, issuerCode V V.omega κ ℓ θ H R Y j

structure issuerFamily (a : actualAlphabet V δ) (H θ C : V.obj) : Prop where
  bound : Inaccessible V δ
  mark : V.sub H (V.app a.H δ)
  ord : V.Ordinal θ
  above : V.mem δ θ
  supplies : ∀ κ, V.mem κ C ↔ ampleIssuer V δ H θ κ
  unbounded : ∀ b, V.mem b δ → ∃ κ, V.mem b κ ∧ V.mem κ C ∧ V.Card κ

theorem strong_issuers (v : levels V δ W) (h : Inaccessible V δ) (s : V.sub H (V.app W δ))
    (k : V.mem κ δ) (w : V.mem V.omega κ) (o : V.Ordinal θ) (q : V.mem δ θ)
    (p : StrongBelow V δ H κ) : ampleIssuer V δ H θ κ := by
  refine ⟨k,w,?_⟩
  intro ℓ l e
  have co : V.mem (supportCutoff ℓ) δ := inaccessible_no_last_rank h _
    (inaccessible_no_last_rank h _ (inaccessible_no_last_rank h _ l))
  obtain ⟨R,Y,j,r,ty,el,_,_,f,c,b,t⟩ := p _ (below_top (below_top (below_top e))) co _ o q
  have a := v.ordinals h.1.1 (at_top _ _) _ k
  have n : NominalIssuer V δ W H κ ℓ θ κ R Y j :=
    ⟨h,v,k,w,e,l,o,q,r,ty,el,f,c,b,t,a,_,w⟩
  exact ⟨_,_,_,issuerCode.write n s⟩

theorem issuerFamily.make (a : actualAlphabet V δ) (w : Woodin V δ)
    (s : V.sub H (V.app a.H δ)) (o : V.Ordinal θ) (q : V.mem δ θ) :
    ∃ C, issuerFamily a H θ C := by
  obtain ⟨C,v⟩ := V.cut δ (push V.omega (push δ (push H (V.env θ))))
    (fun t => V.mem (t 1) (t 0) ∧ ∀ l, V.mem l (t 2) → V.mem (t 0) l →
      ∃ R Y j, issuerCode V (t 1) (t 0) l (t 4) (t 3) R Y j)
    (by repeat first | apply issuerCode.definable | apply ZFCModel.D.atom | apply ZFCModel.D.both |
          apply ZFCModel.D.imp | apply ZFCModel.D.every | apply ZFCModel.D.some)
  change ∀ κ, V.mem κ C ↔ ampleIssuer V δ H θ κ at v
  refine ⟨C,w.1,s,o,q,v,?_⟩
  intro b r
  obtain ⟨κ,g',k,h,c,p⟩ := woodin_strong_above w a.levelsOk s r
  exact ⟨κ,g',(v _).mpr (strong_issuers a.levelsOk w.1 s k c o q p),h⟩


end IU13B2.Dyadic.InternalTree.Loom
