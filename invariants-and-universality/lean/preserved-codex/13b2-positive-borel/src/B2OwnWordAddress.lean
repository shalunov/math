import B2OwnWordInject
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


theorem digitWord.equal (p : digitWord V κ γ n z) (q : digitWord V κ γ m Z)
    (d : V.mem x γ) (e : V.mem y γ) (o : V.Ordinal κ)
    (nw : V.mem n V.omega) (mw : V.mem m V.omega)
    (h : indexTape V κ V.empty x n z H) (g : indexTape V κ V.empty y m Z F)
    (c : V.atPair H n b) (l : V.atPair F m b) : x = y ∧ n = m ∧ z = Z := by
  obtain ⟨v,rfl,t⟩ := p.align q d e o nw mw h g _ nw _ _ c l
  refine ⟨v,rfl,V.laws.ext _ _ ?_⟩
  intro u
  constructor
  · intro r
    obtain ⟨k,j,rfl⟩ := p.1.1.1 _ r
    have a := (q.1.1.2 _ j).2
    rw [t _ j _ _ r a]
    exact a
  intro r
  obtain ⟨k,j,rfl⟩ := q.1.1.1 _ r
  have a := (p.1.1.2 _ j).2
  rw [← t _ j _ _ a r]
  exact a

theorem digitWord.above (p : digitWord V κ γ n z) (nw : V.mem n V.omega)
    (b : n ≠ V.empty) (h : indexTape V κ V.empty x n z H) (c : V.atPair H n y) :
    V.mem γ y := by
  obtain ⟨t,_,rfl⟩ := (omega_split nw).resolve_left b
  rw [← map_at h.map c]
  exact p.positive nw h (at_top _ _)

def addressBit (V : ZFCModel.{0}) (κ γ w a C y : V.obj) :=
  y = γ ∨ ∃ x n z H, V.mem x γ ∧ V.mem n w ∧ n ≠ a ∧ digitWord V κ γ n z ∧
    indexTape V κ a x n z H ∧ V.atPair H n y ∧ V.atPair C x z

theorem addressBit.build (V : ZFCModel.{0}) (κ γ C : V.obj) :
    ∃ B, ∀ y, V.mem y B ↔ V.mem y κ ∧ addressBit V κ γ V.omega V.empty C y := by
  exact V.cut κ (push κ (push γ (push V.omega (push V.empty (V.env C))))) (fun s =>
    addressBit V (s 1) (s 2) (s 3) (s 4) (s 5) (s 0)) (by
      unfold addressBit
      repeat' first | apply digitWord.form | apply indexTape.form | apply ZFCModel.D.atPair |
        apply ZFCModel.D.atom | apply ZFCModel.D.both | apply ZFCModel.D.some |
        apply ZFCModel.D.either | apply ZFCModel.D.neg
      all_goals sets16410)

end IU13B2.Dyadic.InternalTree.Loom
