import B2InsideCut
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


def innerAtom (V : ZFCModel.{0}) (b : Bool) : innerCriterion V :=
  fun s _ i k _ => ∃ x, V.atPair s i x ∧ ∃ y, V.atPair s k y ∧ testAt V b x y

def innerAnd (V : ZFCModel.{0}) : innerCriterion V := fun s _ D _ _ => V.mem s D
def innerMinus (V : ZFCModel.{0}) : innerCriterion V := fun s _ D _ _ => ¬V.mem s D
def innerProj (V : ZFCModel.{0}) : innerCriterion V :=
  fun s _ D n i => ∃ t, V.mem t D ∧ chartColumn V n s t i

theorem innerAtom.ticket (V : ZFCModel.{0}) (b : Bool) : innerTicket V (innerAtom V b) := by
  intro i j k l m
  unfold innerAtom
  repeat' first | apply relativeTicket.output | apply fixedTest.ticket

theorem innerAnd.ticket (V : ZFCModel.{0}) : innerTicket V (innerAnd V) :=
  fun _ _ _ _ _ => relativeTicket.mem _ _ _

theorem innerMinus.ticket (V : ZFCModel.{0}) : innerTicket V (innerMinus V) :=
  fun _ _ _ _ _ => (relativeTicket.mem _ _ _).neg

theorem innerProj.ticket (V : ZFCModel.{0}) : innerTicket V (innerProj V) := by
  intro i j k l m
  unfold innerProj
  apply relativeTicket.hit
  have col (n s t i : Nat) : relativeTicket V (fun _ h => chartColumn V (h n) (h s) (h t) (h i)) := by
    have p : relativeTicket V (fun _ h => ∀ a x, V.atPair (h s) a x →
        ∀ b y, V.atPair (h t) b y → V.mem a (h n) → a ≠ h i → a = b → x = y) := by
      repeat' first | apply relativeTicket.eachEdge | apply relativeTicket.neg | apply relativeTicket.imp |
        apply relativeTicket.mem | apply relativeTicket.eq
    apply p.congr
    intro _ h
    constructor
    · exact fun r a x y u v q l => r _ _ q _ _ l u v rfl
    rintro r a x q _ y l u v rfl
    exact r _ _ _ u v q l
  exact col _ _ _ _

structure innerRules (V : ZFCModel.{0}) (X : V.obj) : Prop where
  atomic : ∀ b, innerRule V X (innerAtom V b)
  neg : innerRule V X (innerMinus V)
  conj : innerRule V X (innerAnd V)
  proj : innerRule V X (innerProj V)

theorem innerRules.rank (v : levels V η H) : innerRules V (V.app H η) := by
  constructor
  · intro b
    apply innerRule.rank v
    unfold innerAtom
    cases b <;> simp only [testAt,Bool.false_eq_true,ite_false,ite_true] <;> sets16410
  · apply innerRule.rank v; unfold innerMinus; sets16410
  · apply innerRule.rank v; unfold innerAnd; sets16410
  apply innerRule.rank v; unfold innerProj chartColumn; sets16410

theorem innerRules.move (h : innerRules V X) (e : innerEmbedding V X Y j) (m : V.mem x X) :
    innerRules V Y :=
  ⟨fun b => (h.atomic b).move (innerAtom.ticket V b) e m,
    h.neg.move (innerMinus.ticket V) e m, h.conj.move (innerAnd.ticket V) e m,
    h.proj.move (innerProj.ticket V) e m⟩

end IU13B2.Dyadic.InternalTree.Loom
