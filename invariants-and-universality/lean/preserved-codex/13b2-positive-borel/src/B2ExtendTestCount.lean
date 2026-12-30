import B2ExtendTestOrdinary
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


theorem rowAssertion.definable (V : ZFCModel.{0}) (u w h i n : Nat) :
    V.D (fun s => rowAssertion V (s u) (s w) (s h)
      (fun x => V.atPair x (s i) (s n)) (fun x => V.atPair x (s i) (s n))) := by
  unfold rowAssertion
  int16410

def slotCount (V : ZFCModel.{0}) (U W H i n : V.obj) :=
  rowAssertion V U W H (fun x => V.atPair x i n) (fun x => V.atPair x i n)

def slotSucc (V : ZFCModel.{0}) (U W H i j : V.obj) :=
  rowAssertion V U W H (fun x => V.app x i = V.succ (V.app x j))
    (fun x => V.app x i = V.succ (V.app x j))

theorem slotSucc.read (s : V.Map x m X) (l : V.mem i m) (r : V.mem j m)
    (ne : i ≠ j) (z : V.mem n X) :
    (∃ t, (V.atPair t j n ∧ V.app t i = V.succ (V.app t j)) ∧
      IU13B1.Large.column V m X x t j) ↔ V.atPair x i (V.succ n) := by
  constructor
  · rintro ⟨t,⟨p,q⟩,_,g,w⟩
    have e := w _ l ne
    rw [q,map_at g p] at e
    rw [← e]
    exact (s.2 _ l).2
  intro h
  obtain ⟨t,g,u,b⟩ := Emb.change_at (a:=j) s z
  refine ⟨t,⟨?_,?_⟩,s,g,u⟩
  · simpa only [b r] using (g.2 _ r).2
  rw [← u _ l ne,map_at s h,b r]

theorem testContext.countStep (c : testContext V m X Y U W H)
    (l : V.mem i m) (r : V.mem j m) (ne : i ≠ j) (x : V.mem n X) (y : V.mem n Y)
    (h : slotCount V U W H j n) (b : slotSucc V U W H i j) :
    slotCount V U W H i (V.succ n) :=
  (c.existsCol r (c.and h b)).congr
    (fun _ s => slotSucc.read ((c.left _).mp s) l r ne x)
    (fun _ s => slotSucc.read ((c.right _).mp s) l r ne y)

end IU13B2.Dyadic.InternalTree.Loom
