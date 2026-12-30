import B2ReadyStock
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

def clockCell (V : ZFCModel.{0}) (n i A x : V.obj) :=
  V.ordered n (V.ordered i (V.ordered A x))

theorem clockCell.unique
    (e : clockCell V n i A x = clockCell V m z B y) :
    n = m ∧ i = z ∧ A = B ∧ x = y := by
  obtain ⟨p,u⟩ := ordered_inj (M := V) e
  obtain ⟨q,v⟩ := ordered_inj (M := V) u
  exact ⟨p,q,ordered_inj (M := V) v⟩

theorem clockSet.decode (ι : Inclusion V N₀) (h : stageStock V δ W H κ D)
    {B : N₀.obj} (r : clockSet N₀ (ι.j D) B) (u : N₀.obj) :
    N₀.mem u B ↔ ∃ n i A x, N₀.mem n N₀.omega ∧ N₀.mem i N₀.omega ∧
      readyStage V δ W H κ A x ∧ u = clockCell N₀ n i (ι.j A) (ι.j x) := by
  refine (r u).trans ⟨?_,?_⟩
  · rintro ⟨n,i,b,nw,iw,w,rfl⟩
    obtain ⟨z,v,rfl⟩ := (ι.members _ _).mp w
    obtain ⟨A,x,rfl,t'⟩ := (h z).mp v
    exact ⟨n,i,A,x,nw,iw,t',by rw [ι.ordered]; rfl⟩
  rintro ⟨n,i,A,x,nw,iw,w,rfl⟩
  exact ⟨n,i,_,nw,iw,(ι.mem _ _).mpr ((h _).mpr ⟨A,x,rfl,w⟩),by rw [ι.ordered]; rfl⟩

def clockAt (V : ZFCModel.{0}) (n i A x u : V.obj) :=
  ∃ a b, a = V.ordered A x ∧ b = V.ordered i a ∧ u = V.ordered n b

theorem clockAt.eq : clockAt V n i A x u ↔ u = clockCell V n i A x := by
  constructor
  · rintro ⟨_,_,rfl,rfl,rfl⟩
    rfl
  exact fun a => ⟨_,_,rfl,rfl,a⟩

theorem clockAt.definable (V : ZFCModel.{0}) (n i a x u : Nat) :
    V.D (fun s => clockAt V (s n) (s i) (s a) (s x) (s u)) := by
  unfold clockAt
  sets16410


end IU13B2.Dyadic.InternalTree.Loom
