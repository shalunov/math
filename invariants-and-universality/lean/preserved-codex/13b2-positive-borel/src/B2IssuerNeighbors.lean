import B2ShiftedOutcome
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

/-- A local arrow has its literal issuer as label, and carries the
    incoming support within the next critical point. -/
structure adjacentArrow (V : ZFCModel.{0}) (L I J B D P i j f : V.obj)
    (a : issuedEdge V (V.app L i) (V.app L j) f) : Prop where
  fromStage : V.mem i B
  toStage : V.mem j B
  advances : V.atPair I i j
  short : StageArrow V J i j f
  label : V.app P i = a.j
  left : V.sub (V.app D i) a.κ
  critical : V.sub a.κ (V.app L i)
  length : V.app D j = a.ℓ

/-- The incoming square is checked only at neighbors. There is no
    prescribed target, root embedding, or condition on a copy position. -/
structure issuerNeighbors (V : ZFCModel.{0}) (L I J B D P T Z : V.obj) : Prop where
  first : V.mem V.empty B
  times : V.sub B V.omega
  lengths : V.Map D B T
  zero : V.app D V.empty = V.empty
  labels : V.Map P B Z
  next : ∀ i, V.mem i B → ∃ j f, ∃ a : issuedEdge V (V.app L i) (V.app L j) f,
    adjacentArrow V L I J B D P i j f a
  pred : ∀ j, V.mem j B → j ≠ V.empty →
    ∃ i f, ∃ a : issuedEdge V (V.app L i) (V.app L j) f,
      adjacentArrow V L I J B D P i j f a ∧ seedClosed V a.κ (V.app L i) ∧
      (∀ v, V.mem v B → V.atPair I v j → TreeStep V I v i) ∧
      V.app (V.app P j) (V.app L j) = V.app a.j (V.app L i) ∧
      ∀ x, V.mem x (V.app L i) → V.app (V.app P j) (V.app f x) = V.app a.j x

theorem adjacentArrow.labelsAt {a : issuedEdge V (V.app L i) (V.app L j) f}
    (e : adjacentArrow V L I J B D P i j f a) :
    V.atPair (V.app P i) (V.app L i) (V.app (V.app P i) (V.app L i)) ∧
    ∀ x, V.mem x (V.app L i) → V.atPair (V.app P i) x (V.app (V.app P i) x) := by
  rw [e.label]
  have z := issuer_below a.issuer _ a.issuer.ax
  exact ⟨(a.issuer.el.1.2 _ z).2, fun _ m =>
    (a.issuer.el.1.2 _ (a.issuer.r.trans a.issuer.θo (at_top _ _) _ z _ m)).2⟩


end IU13B2.Dyadic.InternalTree.Loom
