import B2OwnShiftUniform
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


def wordLive (V : ZFCModel.{0}) (κ W n f : V.obj) :=
  ∀ t, wordOrdered V n κ t →
    ∃ y, V.mem y W ∧ V.atPair f t y ∧ ∀ z, V.atPair f t z → z = y

theorem wordLive.iff : wordLive V κ W n f ↔ wordOperation V κ W n f := by
  constructor
  · intro a t l
    obtain ⟨y,w,u,d⟩ := a t (wordOrdered.iff.mpr ⟨l.1,l.2⟩)
    have e : V.app f t = y := V.laws.application _ _ _ u d
    exact ⟨e.symm ▸ w,e.symm ▸ u,fun _ h => e.trans (d _ h).symm⟩
  intro a t l
  obtain ⟨m,o⟩ := wordOrdered.iff.mp l
  obtain ⟨w,u,d⟩ := a _ ⟨m,o⟩
  exact ⟨_,w,u,fun _ t => (d _ t).symm⟩

def wordCell (V : ZFCModel.{0}) (κ W A ω₀ x : V.obj) :=
  ∃ n z f, (∃ y, x = V.ordered n y ∧ y = V.ordered z f) ∧ V.mem n ω₀ ∧
    wordOrdered V n κ z ∧ V.mem f A ∧ wordLive V κ W n f

theorem wordCell.stock (V : ZFCModel.{0}) (κ W A : V.obj) :
    ∃ U, ∀ x, V.mem x U ↔ wordCell V κ W A V.omega x := by
  obtain ⟨P,p⟩ := V.cartesian V.omega κ
  obtain ⟨Q,q⟩ := V.cartesian (V.power P) A
  obtain ⟨R,r⟩ := V.cartesian V.omega Q
  obtain ⟨U,e⟩ := V.cut R (push κ (push W (push A (V.env V.omega))))
    (fun s => wordCell V (s 1) (s 2) (s 3) (s 4) (s 0))
    (by unfold wordCell wordLive wordOrdered; sets16410)
  refine ⟨U,fun x => (e x).trans (and_iff_right_of_imp ?_)⟩
  change wordCell V κ W A V.omega x → V.mem x R
  rintro ⟨n,z,f,⟨_,rfl,rfl⟩,a,b,c,_⟩
  exact (product_entry r _ _).mpr ⟨a,(product_entry q _ _).mpr
    ⟨finiteWord.bound p a b.1,c⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
