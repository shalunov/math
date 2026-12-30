import B2OwnRoomBounds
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {M₁ M₂ J₁ J₂ T₁ T₂ k₁ k₂ x₁ y₁ z₁ z₂ X₁ X₂ o₀ o₁ o₂ : V.obj}

theorem boardPoint.image (a₁ : IU13B1.Large.Elementary V X Y j)
    (s : V.isTrans X) (t : V.isTrans Y) (p : V.mem (boardPoint V a n x y M₁ J) X) :
    V.app j (boardPoint V a n x y M₁ J) =
      boardPoint V (V.app j a) (V.app j n) (V.app j x) (V.app j y) (V.app j M₁) (V.app j J) := by
  unfold boardPoint at *
  have q := (sharp_ambient_ordered_mem_fields s p).2
  have r := (sharp_ambient_ordered_mem_fields s q).2
  have u := (sharp_ambient_ordered_mem_fields s r).2
  have v := (sharp_ambient_ordered_mem_fields s u).2
  rw [a₁.ordered s t p,a₁.ordered s t q,a₁.ordered s t r,a₁.ordered s t u,a₁.ordered s t v]

theorem boardPoint.bitFixed (a₁ : IU13B1.Large.Elementary V X Y j)
    (s : V.isTrans X) (t : V.isTrans Y) (o : V.mem V.omega X)
    (h : V.mem x X) (w : V.sub x V.omega) : V.app j x = x := by
  have e := innerEmbedding.ofFull a₁ s t
  obtain ⟨b,r⟩ := actual_selected_omega_fixed a₁ s t o
  have v : V.sub (V.app j x) (V.app j V.omega) :=
    (e.read (relativeTicket.sub V 0 1) (push x (V.env V.omega))
      (by rintro (_|n);exact h;exact o)).mp w
  rw [b] at v
  apply V.laws.ext
  intro i
  by_cases l : V.mem i V.omega
  · have k := a₁.mem_iff (s _ o _ l) h
    rw [r i l] at k
    exact k
  exact ⟨fun p => (l (v _ p)).elim,fun p => (l (w _ p)).elim⟩

theorem innerEmbedding.table (e : innerEmbedding V X Y j) (p : V.mem f X)
    (l : V.mem A X) (m : V.mem B X) (u : V.Map f A B) :
    V.Map (V.app j f) (V.app j A) (V.app j B) :=
  (e.read (relativeTicket.map V 0 1 2) (push f (push A (V.env B)))
    (by rintro (_|_|n);exact p;exact l;exact m)).mp u

theorem recordAdd.image (e : innerEmbedding V X Y j)
    (p : V.mem (recordAdd V M₁ n m) X) (q : V.mem M₁ X) (v : V.mem n X) (b : V.mem m X) :
    V.app j (recordAdd V M₁ n m) = recordAdd V (V.app j M₁) (V.app j n) (V.app j m) :=
  (e.read (relativeTicket.addRecord V 0 1 2 3)
    (push (recordAdd V M₁ n m) (push M₁ (push n (V.env m))))
    (by rintro (_|_|_|k);exact p;exact q;exact v;exact b)).mp rfl

end IU13B2.Dyadic.InternalTree.Loom
