import B2EarlierValidity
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


theorem earlierTable.insideTicket (V : ZFCModel.{0}) (a i j k : Nat) :
    relativeTicket V (fun _ s => earlierTable V (s a) (s i) (s j) (s k)) := by
  unfold earlierTable earlierPower
  repeat' first | apply relativeTicket.map | apply relativeTicket.sub |
    apply relativeTicket.mem | apply relativeTicket.both | apply relativeTicket.hit |
    apply relativeTicket.inside | apply relativeTicket.iff

def earlierStock (V : ZFCModel.{0}) (w Q k ℓ I K Z P E F : V.obj) :=
  V.mem k ℓ ∧ V.mem ℓ Q ∧ V.mem I Q ∧ V.mem K Q ∧ V.mem Z Q ∧ V.mem P Q ∧
  V.mem E Q ∧ V.mem F Q ∧
  (∀ x, V.mem x Q → (V.mem x I ↔ subtreeTuples V true ℓ w x)) ∧
  (∀ x, V.mem x Q → (V.mem x K ↔ subtreeTuples V false k w x)) ∧
  earlierProduct V K Z ∧ earlierProduct V I P ∧ earlierTable V Q K I E ∧
    earlierTable V Q Z P F

theorem earlierStock.ticket (V : ZFCModel.{0}) (w a k l i b z p e f : Nat) :
    relativeTicket V (fun _ s => earlierStock V (s w) (s a) (s k) (s l) (s i) (s b) (s z)
      (s p) (s e) (s f)) := by
  unfold earlierStock
  repeat' first | apply earlierTable.insideTicket | apply earlierProduct.ticket |
    apply earlierTuples | apply relativeTicket.inside | apply relativeTicket.iff |
    apply relativeTicket.mem | apply relativeTicket.both

theorem earlierStock.read (r : earlierStock V V.omega Q k ℓ I K Z P E F)
    (l : chartLists V Q) : subtreeOwner V Q k ℓ I K Z P E F := by
  obtain ⟨w,v,i,c,z,p,e,f,lt,kt,a,b,t,u⟩ := r
  have km := l.trans _ v _ w
  refine ⟨km,v,w,?_,?_,earlierProduct.iff.mp a,earlierProduct.iff.mp b,
    t.table l.trans c i e,u.table l.trans z p f⟩
  · intro x
    rw [← subtreeTuples.distinct]
    refine ⟨fun a => (lt _ (l.trans _ i _ a)).mp a,?_⟩
    intro a
    obtain ⟨n,b,g⟩ := a.1
    exact (lt _ (l.tuple b (fixedMapUp (l.trans _ v) g))).mpr a
  intro x
  rw [← subtreeTuples.plain]
  refine ⟨fun a => (kt _ (l.trans _ c _ a)).mp a,?_⟩
  intro a
  obtain ⟨n,b,g⟩ := a.1
  exact (kt _ (l.tuple b (fixedMapUp (l.trans _ km) g))).mpr a

end IU13B2.Dyadic.InternalTree.Loom
