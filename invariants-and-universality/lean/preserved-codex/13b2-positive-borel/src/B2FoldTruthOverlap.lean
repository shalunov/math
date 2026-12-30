import B2FoldTruthWidth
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


theorem foldedPosition.overlap (s₁ : foldedPosition V T D Z p k N j T' Q Y i π)
    (a : Elementary V T T' j) (b : V.isTrans T')
    (c : Elementary V X T' f) (tx : V.isTrans X) (d : stageTower V T')
    (h : V.mem B X) (l : V.mem w X) (m : V.mem k T) (o : V.Ordinal k)
    (eq : V.app f w = V.app j k)
    (r : V.mem β T') (o' : V.Ordinal β) (q : V.mem (V.app j k) β)
    (y : stageLevel V T' β (V.app f B)) (tb : V.isTrans B) (bd : V.mem B D) (td : V.isTrans D)
    (e : ∀ x, V.mem x D → V.app j (V.app p x) = V.app f x)
    (u₁ : ∀ x, V.mem x B → V.app p x = V.app u x) :
    ∃ C, V.mem C X ∧ stageLevel V X w C ∧ V.mem C B ∧ V.app f C = V.app j Q ∧
      ∀ x, V.mem x C → V.app i x = V.app u x := by
  have wo : V.Ordinal w := by
    have read := innerEmbedding.ofFull c tx b
    have g : relativeTicket V (fun _ s => V.Ordinal (s 0)) :=
      relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
    exact (read.read g (V.env w) (fun _ => l)).mpr (show V.Ordinal (V.app f w) by
      rw [eq]; exact a.map_ordinal b m o)
  obtain ⟨C,x,z,_,_⟩ := ((stageTower.shift c tx b l).mpr d) _ l wo
  have cut := (stageLevel.image c tx b l x).mp z
  rw [eq] at cut
  have cap := (a.1.2 _ s₁.rank).1
  have shift := d.same (a.1.2 _ m).1 (a.map_ordinal b m o) cap s₁.image (c.1.2 _ x).1 cut
  have v := d.compare r o' (c.1.2 _ h).1 y q cap s₁.image
  rw [← shift] at v
  have cb := (c.mem_iff x h).mp v
  refine ⟨C,x,z,cb,shift,?_⟩
  intro x l
  have xb := tx _ h _ (tb _ cb _ l)
  have xc := tx _ h _ cb
  have xd := td _ (td _ bd _ cb) _ l
  have cx : V.mem (V.app j (V.app p x)) (V.app j Q) := by
    rw [e _ xd,← shift]
    exact (c.mem_iff xb xc).mpr l
  exact (s₁.agrees _ xd cx).trans (u₁ _ (tb _ cb _ l))

end IU13B2.Dyadic.InternalTree.Loom
