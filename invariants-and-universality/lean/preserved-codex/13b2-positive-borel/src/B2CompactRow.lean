import B2CompactRecover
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


def lightCell (V : ZFCModel.{0}) (D e o p i x : V.obj) :=
  ∃ y, V.mem y p ∧ lightStamp V D e o i x y

theorem lightCell.ticket (V : ZFCModel.{0}) (D e o p i x : Nat) :
    relativeTicket V (fun _ s => lightCell V (s D) (s e) (s o) (s p) (s i) (s x)) := by
  unfold lightCell
  apply relativeTicket.hit
  apply lightStamp.ticket

def lightRow (V : ZFCModel.{0}) (D e o U p f : V.obj) :=
  ∀ i, V.mem i o → ∀ x, V.mem x U →
    (lightCell V D e o p i x ↔ V.atPair f i x)

theorem lightRow.code (V : ZFCModel.{0}) (D e o U p f : Nat) :
    V.D (fun s => lightRow V (s D) (s e) (s o) (s U) (s p) (s f)) := by
  unfold lightRow lightCell lightStamp
  int16410

theorem lightReserve.pack (a : lightReserve V D V.empty V.omega A)
    (f : V.obj) :
    ∃ p, V.mem p (V.power (V.power A)) ∧ lightRow V D V.empty V.omega (V.power A) p f := by
  obtain ⟨p,w⟩ := V.cut (V.power A) (push D (push f (push (V.power A) (push V.empty (V.env V.omega)))))
    (fun s => ∃ i, V.mem i (s 5) ∧ ∃ x, V.mem x (s 3) ∧ V.atPair (s 2) i x ∧
      lightStamp V (s 1) (s 4) (s 5) i x (s 0)) (by unfold lightStamp; int16410)
  change ∀ y, V.mem y p ↔ V.mem y (V.power A) ∧ (∃ i, V.mem i V.omega ∧
    ∃ x, V.mem x (V.power A) ∧ V.atPair f i x ∧ lightStamp V D V.empty V.omega i x y) at w
  refine ⟨p,(V.laws.power_spec _ _).mpr fun _ t => ((w _).mp t).1,?_⟩
  intro i iw x xu
  constructor
  · rintro ⟨y,k,v⟩
    obtain ⟨_,j,jw,z,_,e,t⟩ := (w _).mp k
    obtain ⟨rfl,rfl⟩ := a.recover iw jw v t
    exact e
  intro e
  obtain ⟨y,q,r⟩ := a.stamp iw xu
  exact ⟨y,(w _).mpr ⟨q,i,iw,x,xu,e,r⟩,r⟩

end IU13B2.Dyadic.InternalTree.Loom
