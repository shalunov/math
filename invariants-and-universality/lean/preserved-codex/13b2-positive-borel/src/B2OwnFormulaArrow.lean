import B2OwnFormulaQuotient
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



def deskArrow (V : ZFCModel.{0}) (o X T i κ ℓ I K E F W q : V.obj) :=
  V.isTrans X ∧ V.isTrans T ∧ internalElementary V o X T i ∧
  deskSpan V X T i I ∧ deskQuotient V X T i I K E F W q ∧
  (∀ s, V.mem s I ↔ (∃ n, V.mem n o ∧ LevyGraph V s n ℓ) ∧ DistinctSeedCoordinates V s) ∧
  (∀ s, V.mem s K ↔ ∃ n, V.mem n o ∧ V.Map s n κ) ∧ V.mem κ ℓ

theorem deskArrow.form (V : ZFCModel.{0}) (o x t i c l p k e f w q : Nat) :
    V.D (fun s => deskArrow V (s o) (s x) (s t) (s i) (s c) (s l) (s p) (s k) (s e) (s f) (s w) (s q)) := by
  unfold deskArrow Sets.isTrans LevyGraph DistinctSeedCoordinates
  repeat' first | apply move_elementary | apply deskSpan.form | apply deskQuotient.form | apply ZFCModel.D.atom | apply ZFCModel.D.equal | apply ZFCModel.D.orderedEq | apply ZFCModel.D.graph | apply ZFCModel.D.atPair | apply ZFCModel.D.both | apply ZFCModel.D.iff | apply ZFCModel.D.imp | apply ZFCModel.D.some | apply ZFCModel.D.every

theorem deskArrow.read :
    deskArrow V V.omega X T i κ ℓ I K E F W q ↔ widthArrow V X T i κ ℓ I K E F W q := by
  unfold deskArrow
  rw [elementary_code,deskQuotient.read]
  constructor
  · rintro ⟨a,b,c,d,e,g,h,l⟩
    exact ⟨a,b,c,(deskSpan.read c.1).mp d,e,g,h,l⟩
  intro g
  exact ⟨g.trans,g.target,g.arrow,(deskSpan.read g.arrow.1).mpr g.span,
    g.classes,g.labels,g.tuples,g.less⟩

end IU13B2.Dyadic.InternalTree.Loom
