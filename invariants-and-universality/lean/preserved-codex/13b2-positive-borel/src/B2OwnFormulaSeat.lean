import B2OwnFormulaInk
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


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


variable {J₁ U₁ E₁ C₁ R₁ F₁ A₁ L₀ L₁ D₀ D₁ E₀ W₀ R₀ : V.obj}
variable {a₂ : issuedArena G a₀ ξ}

variable {M₁ M₂ J₂ x₁ y₁ X₁ X₂ O₁ O₂ R₂ : V.obj}
variable {s₁ : arenaSetup a₂ D i J K F A f}

variable {s₂ s₃ s₄ : turnState V} {b₂ b₃ b₄ : turnRecord V} {bit : Prop}

def deskPosition (V : ZFCModel.{0}) (z n x y M J a : V.obj) :=
  ∃ b, deskRow V n x y M J b ∧ a = V.ordered z b

theorem deskPosition.form (V : ZFCModel.{0}) (z n x y m j a : Nat) :
    V.D (fun s => deskPosition V (s z) (s n) (s x) (s y) (s m) (s j) (s a)) := by
  unfold deskPosition
  repeat' first | apply deskRow.form | apply ZFCModel.D.orderedEq | apply ZFCModel.D.both | apply ZFCModel.D.some

theorem deskPosition.read :
    deskPosition V V.empty n x y M₁ J₁ a ↔ a = boardPoint V V.empty n x y M₁ J₁ := by
  unfold deskPosition
  simp only [deskRow.read,exists_eq_left]
  rfl

def deskLink (V : ZFCModel.{0}) (o z D δ κ ρ H T ξ K I P L A f : V.obj)
    (s t : turnState V) (b : turnRecord V) :=
  deskStep V o s.X b.B t.X b.E b.t z b.l b.w ∧
  deskPin V o D b.B b.k δ κ ρ H ∧
  (∃ m, deskMark V o z D T ξ K I s.X s.j s.n s.x s.y s.R m b.p b.l b.B b.k b.g b.w b.t b.e b.E) ∧
  deskRoute V D s.j b.E t.j ∧
  ∃ c x y, deskRow V b.B b.k b.g b.t b.l c ∧ deskPosition V z s.n s.x s.y s.M s.J x ∧
    deskPosition V z t.n t.x t.y t.M t.J y ∧
    deskInk V o δ s.n s.x s.y s.θ s.R t.n t.x t.y t.R b.l b.w c ∧
    deskTrace V o z t.j P L A f b.E x y

theorem deskLink.form (V : ZFCModel.{0}) (o z D δ κ ρ H T ξ K I P L A f
    X j θ n x y M J R X' j' θ' n' x' y' M' J' R' p e E w t B k g l : Nat) :
    V.D (fun s => deskLink V (s o) (s z) (s D) (s δ) (s κ) (s ρ) (s H) (s T) (s ξ) (s K) (s I) (s P) (s L) (s A) (s f)
      (turnState.mk (s X) (s j) (s θ) (s n) (s x) (s y) (s M) (s J) (s R))
      (turnState.mk (s X') (s j') (s θ') (s n') (s x') (s y') (s M') (s J') (s R'))
      (turnRecord.mk (s p) (s e) (s E) (s w) (s t) (s B) (s k) (s g) (s l))) := by
  unfold deskLink
  repeat' first | apply deskStep.form | apply deskPin.form | apply deskMark.form | apply deskRoute.form | apply deskRow.form | apply deskPosition.form | apply deskInk.form | apply deskTrace.form | apply ZFCModel.D.both | apply ZFCModel.D.some


end IU13B2.Dyadic.InternalTree.Loom
