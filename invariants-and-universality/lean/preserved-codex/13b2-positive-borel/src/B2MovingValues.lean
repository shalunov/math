import B2VariedRun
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

variable {C D' s' r' b' z' h' l' k' : V.obj}

variable {Q'' J' L' Y' M' : a'.ext.obj}

variable {A' B' U' n' : a'.ext.obj}

def variedCopy (a : actualAlphabet V δ) (H θ : V.obj) (P U L Z G : a.ext.obj) :=
  (∃ X, a.ext.Map G a.ext.omega X) ∧
  (∀ n b κ A x, a.ext.mem n a.ext.omega →
    a.ext.app U n = a.emb.j (clockCell V b κ A x) →
    Elementary a.ext (a.emb.j A) Z (a.ext.app G n)) ∧
  ∀ n b κ A x k' ℓ R Y j, ∀ m : localMove V δ a.H H κ ℓ θ R Y j A,
    a.ext.mem n a.ext.omega →
    a.ext.app U n = a.emb.j (clockCell V b κ A x) →
    a.ext.app U (a.ext.succ n) = a.emb.j (clockCell V ℓ k' m.T (V.app m.f x)) →
    a.ext.app L (a.ext.app P n) =
      a.emb.j (movingLetter V ℓ (clockCell V ℓ k' m.T (V.app m.f x)) m.issue.record) →
    ∀ z, V.mem z A → a.ext.app (a.ext.app G (a.ext.succ n)) (a.emb.j (V.app m.f z)) =
      a.ext.app (a.ext.app G n) (a.emb.j z)

def imageRow (V : ZFCModel.{0}) (U G n z : V.obj) :=
  ∃ u b κ A x g, V.atPair U n u ∧ clockAt V b κ A x u ∧ V.atPair G n g ∧ V.atPair g κ z

theorem mapped_minimum (V : ZFCModel.{0}) (U G Z : V.obj)
    (p : ∀ n, V.mem n V.omega → ∃ z, V.mem z Z ∧ imageRow V U G n z) :
    ∃ n z, V.mem n V.omega ∧ imageRow V U G n z ∧
      ∀ y, V.mem y Z → imageRow V U G (V.succ n) y → ¬ V.mem y z := by
  obtain ⟨T,t⟩ := V.cut Z (push V.omega (push U (V.env G)))
    (fun s => ∃ n, V.mem n (s 1) ∧ imageRow V (s 2) (s 3) n (s 0))
    (by unfold imageRow clockAt; sets16410)
  change ∀ z, V.mem z T ↔ V.mem z Z ∧ ∃ n, V.mem n V.omega ∧ imageRow V U G n z at t
  obtain ⟨_,a,b⟩ := p _ V.laws.infinity.1.1
  obtain ⟨z,l,q⟩ := V.laws.foundation _ (nonempty_set ((t _).mpr ⟨a,_,V.laws.infinity.1.1,b⟩))
  obtain ⟨_,n,k,v⟩ := (t _).mp l
  exact ⟨n,z,k,v,fun y r s m => q _ m ((t _).mpr ⟨r,_,V.laws.infinity.1.2 _ k,s⟩)⟩

theorem clockInclusion (ι : Inclusion V N₀) (b κ A x : V.obj) :
    ι.j (clockCell V b κ A x) = clockCell N₀ (ι.j b) (ι.j κ) (ι.j A) (ι.j x) := by
  simp only [clockCell,ι.ordered]


end IU13B2.Dyadic.InternalTree.Loom
