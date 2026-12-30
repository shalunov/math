import B2RelativeTraceRead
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


def localRow (V : ZFCModel.{0}) (X K D f : V.obj) :=
  V.sub D K ∧ ∃ C, V.mem C X ∧ V.Map f D C

theorem localRow.ticket (V : ZFCModel.{0}) (k d f : Nat) :
    relativeTicket V (fun X s => localRow V X (s k) (s d) (s f)) := by
  unfold localRow
  repeat' first | apply relativeTicket.sub | apply relativeTicket.some |
    apply relativeTicket.map | apply relativeTicket.both

theorem localRow.map (m : localRow V X K D f) (t : V.isTrans X) : V.Map f D X := by
  obtain ⟨_,_,w,l⟩ := m
  exact fixedMapUp (t _ w) l

/-- Compare three chosen rows and admit every comparison from below
on the very same shortened pair. -/
def localRibbon (V : ZFCModel.{0}) (X A K D P U f g h : V.obj) :=
  ∃ i, V.mem i A ∧ V.Map i D A ∧ ∃ j, V.mem j A ∧ V.Map j P A ∧
    ∃ z, V.mem z A ∧ V.Map z U A ∧ sameRows V f i h z ∧ sameRows V g j h z ∧
      ∀ C, V.mem C X → V.sub C K → ∀ r, V.mem r A → V.Map r C A →
        ∃ b, V.mem b X ∧ localRow V X K C b ∧ sameRows V b r f i ∧ sameRows V b r g j

theorem localRibbon.ticket (V : ZFCModel.{0}) (a k d p u f g h : Nat) :
    relativeTicket V (fun X s => localRibbon V X (s a) (s k) (s d) (s p)
      (s u) (s f) (s g) (s h)) := by
  unfold localRibbon
  repeat' first | apply localRow.ticket | apply sameRows.ticket | apply relativeTicket.map |
    apply relativeTicket.sub | apply relativeTicket.hit | apply relativeTicket.some |
    apply relativeTicket.inside | apply relativeTicket.each |
    apply relativeTicket.imp | apply relativeTicket.both

end IU13B2.Dyadic.InternalTree.Loom
