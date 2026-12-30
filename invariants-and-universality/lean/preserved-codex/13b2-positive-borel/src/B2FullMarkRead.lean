import B2FullMarkChoose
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


def rowValue (V : ZFCModel.{0}) (g s x b : V.obj) :=
  ∃ a, V.atPair g x a ∧ ∃ c, V.atPair s x c ∧ V.atPair a c b

theorem rowValue.ticket (V : ZFCModel.{0}) (g s x b : Nat) :
    relativeTicket V (fun _ e => rowValue V (e g) (e s) (e x) (e b)) := by
  apply relativeTicket.output
  apply relativeTicket.output
  apply relativeTicket.atPair

def readsAll (V : ZFCModel.{0}) (X D g s : V.obj) :=
  (∀ x, V.mem x D → ∃ b, V.mem b X ∧ rowValue V g s x b) →
    ∃ C, V.mem C X ∧ ∃ w, V.mem w X ∧ V.Map w D C ∧
      ∀ x, V.mem x D → ∃ b, V.atPair w x b ∧ rowValue V g s x b

theorem readsAll.ticket (V : ZFCModel.{0}) (d g s : Nat) :
    relativeTicket V (fun X e => readsAll V X (e d) (e g) (e s)) := by
  unfold readsAll
  repeat' first | apply rowValue.ticket | apply relativeTicket.imp | apply relativeTicket.inside |
    apply relativeTicket.some | apply relativeTicket.map | apply relativeTicket.both | apply relativeTicket.output

theorem readsAll.rank {g₁ : V.obj} (h : Inaccessible V η) (v : levels V η H) (d : V.mem D (V.app H η)) :
    readsAll V (V.app H η) D g₁ W := by
  intro p
  obtain ⟨P,u⟩ := V.relate D (V.app H η) (push g₁ (V.env W))
    (fun s => rowValue V (s 2) (s 3) (s 0) (s 1)) (by unfold rowValue; sets16410)
  change V.Rel D (V.app H η) P (rowValue V g₁ W) at u
  obtain ⟨f,m,r⟩ := select u p
  obtain ⟨C,y,c⟩ := rank_image_closed h v d m
  have mf : V.Map f D C := ⟨m.1,fun _ q => ⟨(c _).mpr ⟨_,q,(m.2 _ q).2⟩,(m.2 _ q).2⟩⟩
  exact ⟨C,y,_,rank_map_mem h v d y mf,mf,fun _ q => ⟨_,(mf.2 _ q).2,r _ q⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
