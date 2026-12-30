import B2IssuerContinuations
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

def stageStock (V : ZFCModel.{0}) (δ W H κ D : V.obj) :=
  ∀ u, V.mem u D ↔ ∃ A x, u = V.ordered A x ∧ readyStage V δ W H κ A x

def stageTest (V : ZFCModel.{0}) (B H κ u : V.obj) :=
  ∃ A x, u = V.ordered A x ∧ V.mem A B ∧ V.isTrans A ∧ V.mem κ A ∧ V.mem x A ∧
    (∀ i, V.mem i κ → (V.mem i H ↔ V.mem i x)) ∧
    ∀ i z, V.mem i κ → V.mem z κ → (V.atPair H i z ↔ V.atPair x i z)

theorem stageStock.make (c : moveSystem a' H κ θ d R) : ∃ D, stageStock V δ a'.H H κ D := by
  let B := V.app a'.H δ
  obtain ⟨U,p⟩ := V.cartesian B B
  obtain ⟨D,m⟩ := V.cut U (push B (push H (V.env κ)))
    (fun s => stageTest V (s 1) (s 2) (s 3) (s 0))
    (by unfold stageTest Sets.isTrans; sets16410)
  change ∀ u, V.mem u D ↔ V.mem u U ∧ stageTest V B H κ u at m
  have t := a'.levelsOk.trans c.bound.1.1 (at_top _ _)
  refine ⟨D,fun u => (m u).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,A,x,rfl,y,v,k,l,g',e⟩
    exact ⟨A,x,rfl,y,v,k,l,g',e⟩
  rintro ⟨A,x,rfl,v⟩
  exact ⟨(p _).mpr ⟨A,x,v.small,t _ v.small _ v.test,rfl⟩,A,x,rfl,v.small,v.trans,
    v.critical,v.test,v.bits,v.comparisons⟩

def clockSet (V : ZFCModel.{0}) (D U : V.obj) :=
  ∀ u, V.mem u U ↔ ∃ n i b, V.mem n V.omega ∧ V.mem i V.omega ∧ V.mem b D ∧
    u = V.ordered n (V.ordered i b)

theorem clockSet.make (V : ZFCModel.{0}) (D : V.obj) : ∃ U, clockSet V D U := by
  obtain ⟨L,r⟩ := V.cartesian V.omega D
  obtain ⟨U,s⟩ := V.cartesian V.omega L
  refine ⟨U,fun u => (s u).trans ⟨?_,?_⟩⟩
  · rintro ⟨n,b,v,y,rfl⟩
    obtain ⟨i,z,h,q,rfl⟩ := (r _).mp y
    exact ⟨n,i,z,v,h,q,rfl⟩
  rintro ⟨n,i,z,v,h,q,rfl⟩
  exact ⟨_,_,v,(r _).mpr ⟨i,z,h,q,rfl⟩,rfl⟩


end IU13B2.Dyadic.InternalTree.Loom
