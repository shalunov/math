import B2EarlierDomain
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


def earlierOffer (V : ZFCModel.{0}) (A o k ℓ : V.obj) :=
  ∃ I, V.mem I A ∧ ∃ K, V.mem K A ∧ ∃ Z, V.mem Z A ∧ ∃ P, V.mem P A ∧
  ∃ E, V.mem E A ∧ ∃ F, V.mem F A ∧
    (∀ x, V.mem x A → (V.mem x I ↔ subtreeTuples V true ℓ o x)) ∧
    (∀ x, V.mem x A → (V.mem x K ↔ subtreeTuples V false k o x)) ∧
    earlierProduct V K Z ∧ earlierProduct V I P ∧ earlierTable V A K I E ∧
      earlierTable V A Z P F

theorem earlierTuples (V : ZFCModel.{0}) (flag : Bool) (i j k : Nat) :
    relativeTicket V (fun _ s => subtreeTuples V flag (s i) (s j) (s k)) := by
  cases flag <;> unfold subtreeTuples
  all_goals repeat' first | apply relativeTicket.map | apply relativeTicket.both |
    apply relativeTicket.hit | apply relativeTicket.eachEdge | apply relativeTicket.imp |
    apply relativeTicket.eq

theorem earlierOffer.ticket (V : ZFCModel.{0}) (i j k : Nat) :
    relativeTicket V (fun A s => earlierOffer V A (s i) (s j) (s k)) := by
  unfold earlierOffer
  repeat' first | apply earlierTable.ticket | apply earlierProduct.ticket | apply earlierTuples |
    apply relativeTicket.some | apply relativeTicket.each | apply relativeTicket.iff |
    apply relativeTicket.mem | apply relativeTicket.both

theorem earlierOffer.get (h : earlierOffer V A V.omega k ℓ) (l : chartLists V A)
    (v : V.mem ℓ A) (w : V.mem k ℓ) :
    ∃ I K Z P E F, subtreeOwner V A k ℓ I K Z P E F := by
  obtain ⟨I,i,K,c,Z,z,P,p,E,e,F,f,lt,kt,r,s,t,q⟩ := h
  have km := l.trans _ v _ w
  refine ⟨I,K,Z,P,E,F,km,v,w,?_,?_,earlierProduct.iff.mp r,earlierProduct.iff.mp s,
    t.table l.trans c i e,q.table l.trans z p f⟩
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
