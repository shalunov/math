import B2SubtreeShift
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


theorem innerEmbedding.entry (e : innerEmbedding V X Y j) (a : V.mem A X)
    (b : V.mem B X) (p : V.mem f X) (u : V.Map f A B) (d : V.mem x A) :
    V.app (V.app j f) (V.app j x) = V.app j (V.app f x) := by
  have m : V.Map (V.app j f) (V.app j A) (V.app j B) :=
    (e.read (relativeTicket.map V 2 0 1) (push A (push B (V.env f)))
      (by rintro (_|_|i); exact a; exact b; exact p)).mp u
  have v := e.tx _ a _ d
  have r := e.tx _ b _ (u.2 _ d).1
  exact map_at m ((e.read (relativeTicket.atPair V 2 0 1)
    (push x (push (V.app f x) (V.env f))) (by rintro (_|_|i); exact v; exact r; exact p)).mp
      (u.2 _ d).2)

theorem innerEmbedding.part (e : innerEmbedding V X Y j) (a : V.mem A X)
    (p : V.mem f X) (r : V.mem i X)
    (u : ∀ x y, V.atPair i x y ↔ V.mem x A ∧ V.atPair f x y) :
    ∀ x y, V.atPair (V.app j i) x y ↔ V.mem x (V.app j A) ∧ V.atPair (V.app j f) x y := by
  have t : relativeTicket V (fun _ s => ∀ x y, V.atPair (s 0) x y →
      V.mem x (s 1) ∧ V.atPair (s 2) x y) := by
    apply relativeTicket.eachEdge
    exact (relativeTicket.mem _ _ _).both (relativeTicket.atPair _ _ _ _)
  have s : relativeTicket V (fun _ s => ∀ x y, V.atPair (s 2) x y →
      V.mem x (s 1) → V.atPair (s 0) x y) := by
    apply relativeTicket.eachEdge
    exact (relativeTicket.mem _ _ _).imp (relativeTicket.atPair _ _ _ _)
  let v := push i (push A (V.env f))
  have m : ∀ n, V.mem (v n) X := by rintro (_|_|n); exact r; exact a; exact p
  have b := (e.read t v m).mp (fun x y => (u x y).mp)
  have c := (e.read s v m).mp (fun x y z l => (u x y).mpr ⟨l,z⟩)
  exact fun x y => ⟨b x y,fun k => c x y k.2 k.1⟩

end IU13B2.Dyadic.InternalTree.Loom
