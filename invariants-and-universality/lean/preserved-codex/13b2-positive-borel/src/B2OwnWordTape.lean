import B2OwnIndexRamsey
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


def indexTape (V : ZFCModel.{0}) (κ o x n z H : V.obj) : Prop :=
  (∃ m, m = V.succ n ∧ V.Map H m κ) ∧ V.atPair H o x ∧
    ∀ t, V.mem t n → ∀ j, j = V.succ t → ∀ i b y, V.atPair z t i → V.atPair H t b →
      V.atPair H j y → ∃ f, shiftGraph V i b y f

theorem indexTape.form (V : ZFCModel.{0}) (κ o x n z H : Nat) :
    V.D (fun s => indexTape V (s κ) (s o) (s x) (s n) (s z) (s H)) := by
  unfold indexTape shiftGraph shiftRow
  sets16410

theorem indexTape.map {o : V.obj} (p : indexTape V κ o x n z H) : V.Map H (V.succ n) κ := by
  obtain ⟨_,rfl,w⟩ := p.1
  exact w

theorem natIncrement (nw : V.mem n V.omega) (d : V.mem t₀ n) :
    V.mem (V.succ t₀) (V.succ n) := by
  rcases V.omega_ord.2.2 _ _ (V.laws.infinity.1.2 _ (V.omega_ord.1 _ nw _ d)) nw with e|e|e
  · exact (V.mem_succ _ _).mpr (.inr e)
  · exact below_top e
  rcases (V.mem_succ _ _).mp e with e|e
  · exact (not_self (V.omega_ord.2.1 _ nw _ d _ e)).elim
  exact (not_self (e ▸ d)).elim

theorem indexTape.step (p : indexTape V κ V.empty x n z H) (nw : V.mem n V.omega)
    (m : V.Map z n κ) (d : V.mem t₀ n) : ∃ f, shiftGraph V (V.app z t₀) (V.app H t₀)
      (V.app H (V.succ t₀)) f :=
  p.2.2 _ d _ rfl _ _ _ (m.2 _ d).2 (p.map.2 _ (below_top d)).2 (p.map.2 _ (natIncrement nw d)).2

end IU13B2.Dyadic.InternalTree.Loom
