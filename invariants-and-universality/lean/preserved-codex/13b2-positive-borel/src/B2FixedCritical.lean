import B2CofinalSeries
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

theorem no_decreasing_entry (g : V.Map G V.omega D)
    (p : ∀ n, V.mem n V.omega → V.mem (V.app (V.app G n) κ) Q ∧
      V.atPair (V.app G n) κ (V.app (V.app G n) κ))
    (a : ∀ n, V.mem n V.omega → ∀ x, V.atPair (V.app G n) κ x →
      V.mem (V.app (V.app G (V.succ n)) κ) x) : False := by
  obtain ⟨Z,z⟩ := V.cut Q (push V.omega (push G (V.env κ)))
    (fun s => ∃ n c, V.mem n (s 1) ∧ V.atPair (s 2) n c ∧ V.atPair c (s 3) (s 0))
    (by sets16410)
  change ∀ x, V.mem x Z ↔ V.mem x Q ∧ ∃ n c,
    V.mem n V.omega ∧ V.atPair G n c ∧ V.atPair c κ x at z
  have b (n) (u : V.mem n V.omega) : V.mem (V.app (V.app G n) κ) Z :=
    (z _).mpr ⟨(p _ u).1,n,_,u,(g.2 _ u).2,(p _ u).2⟩
  obtain ⟨x,l,v⟩ := V.laws.foundation _ (nonempty_set (b _ V.laws.infinity.1.1))
  obtain ⟨_,n,c,u,e,t⟩ := (z x).mp l
  rw [← map_at g e] at t
  exact v _ (a _ u _ t) (b _ (V.laws.infinity.1.2 _ u))

def seriesCopy (a : actualAlphabet V δ) (H κ θ : V.obj) (T G Q C : a.ext.obj) :=
  (∃ U, a.ext.Map C a.ext.omega U) ∧
  (∀ n i A x, a.ext.mem n a.ext.omega →
    a.ext.app T n = clockCell a.ext n i (a.emb.j A) (a.emb.j x) →
    Elementary a.ext (a.emb.j A) Q (a.ext.app C n)) ∧
  ∀ n i i' A x ℓ R Y j, ∀ m : localMove V δ a.H H κ ℓ θ R Y j A,
    a.ext.mem n a.ext.omega →
    a.ext.app T n = clockCell a.ext n i (a.emb.j A) (a.emb.j x) →
    a.ext.app T (a.ext.succ n) =
      clockCell a.ext (a.ext.succ n) i' (a.emb.j m.T) (a.emb.j (V.app m.f x)) →
    a.ext.app G i' = a.emb.j m.issue.record →
    ∀ z, V.mem z A → a.ext.app (a.ext.app C (a.ext.succ n)) (a.emb.j (V.app m.f z)) =
      a.ext.app (a.ext.app C n) (a.emb.j z)


end IU13B2.Dyadic.InternalTree.Loom
