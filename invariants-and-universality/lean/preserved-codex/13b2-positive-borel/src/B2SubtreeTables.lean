import B2SubtreeCoordinates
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


def subtreePower (V : ZFCModel.{0}) (Y A P : V.obj) :=
  ∀ x, V.mem x P ↔ V.mem x Y ∧ V.sub x A

theorem subtreePower.image (e : Elementary V X Y j)
    (tx : V.isTrans X) (ty : V.isTrans Y)
    (a : V.mem A X) (p : V.mem (V.power A) X) :
    subtreePower V Y (V.app j A) (V.app j (V.power A)) := by
  intro x
  have z := ty _ (e.1.2 _ p).1
  exact ⟨fun h => ⟨z _ h,(rankSubsetCell.image e tx ty a p (z _ h)).mp h⟩,
    fun h => (rankSubsetCell.image e tx ty a p h.1).mpr h.2⟩

theorem subtreeProduct (e : Elementary V X Y j)
    (tx : V.isTrans X) (ty : V.isTrans Y)
    (a : V.mem A X) (p : V.mem P X) (m : V.Product A A P) :
    V.Product (V.app j A) (V.app j A) (V.app j P) := by
  have r : relativeTicket V (fun _ s => ∀ z, V.mem z (s 0) →
      ∃ x y, z = V.ordered x y ∧ V.mem x (s 1) ∧ V.mem y (s 1)) := by
    apply relativeTicket.inside
    apply relativeTicket.unpair
    exact (relativeTicket.mem _ _ _).both (relativeTicket.mem _ _ _)
  have k := ((innerEmbedding.ofFull e tx ty).read r (push P (V.env A))
    (by rintro (_|i); exact p; exact a)).mp
  have l : ∀ z, V.mem z (V.app j P) →
      ∃ x y, z = V.ordered x y ∧ V.mem x (V.app j A) ∧ V.mem y (V.app j A) :=
    k (by intro z t; obtain ⟨x,y,u,v,w⟩ := (m _).mp t; exact ⟨x,y,w,u,v⟩)
  intro z
  constructor
  · intro h; obtain ⟨x,y,w,u,v⟩ := l _ h; exact ⟨_,_,u,v,w⟩
  rintro ⟨x,y,u,v,rfl⟩
  exact fullRectangle.image e tx ty a a p m u v

structure subtreeTable (V : ZFCModel.{0}) (Y K I E : V.obj) : Prop where
  owns : V.mem E Y
  input : V.mem K Y
  output : V.mem I Y
  total : ∃ P Q, subtreePower V Y K P ∧ subtreePower V Y I Q ∧ V.Map E P Q

theorem subtreeTable.image (e : Elementary V X Y j)
    (tx : V.isTrans X) (ty : V.isTrans Y)
    (a : V.mem A X) (b : V.mem B X) (p : V.mem (V.power A) X)
    (q : V.mem (V.power B) X) (t : V.mem E X) (m : V.Map E (V.power A) (V.power B)) :
    subtreeTable V Y (V.app j A) (V.app j B) (V.app j E) := by
  exact ⟨(e.1.2 _ t).1,(e.1.2 _ a).1,(e.1.2 _ b).1,_,_,
    subtreePower.image e tx ty a p,subtreePower.image e tx ty b q,
    elementary_literal_map_image e tx ty p q t m⟩

end IU13B2.Dyadic.InternalTree.Loom
