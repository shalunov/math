import B2OwnShiftImage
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



theorem DropBit.anyInput (V : ZFCModel.{0}) (x : V.obj) : ∃ z, DropBit V x z := by
  obtain ⟨z,h⟩ := V.cut V.omega (V.env x)
    (fun s => ∃ j, j = V.succ (s 0) ∧ V.mem j (s 1)) (by sets16410)
  refine ⟨z,fun i w => ?_⟩
  change ∀ i, V.mem i z ↔ V.mem i V.omega ∧ ∃ j, j = V.succ i ∧ V.mem j x at h
  simpa only [w,true_and,exists_eq_left] using h i

theorem takeBits.earlier (l : takeBits V y n b) (q : V.mem k n) (w : V.mem n V.omega) :
    takeBits V b k u ↔ takeBits V y k u := by
  have h (i) (t : V.mem i k) := l.within ((ord_mem V.omega_ord w).1 _ q _ t)
  exact ⟨fun g i => (g i).trans (and_congr_right (h i)),
    fun g i => (g i).trans (and_congr_right (fun t => (h i t).symm))⟩

theorem offsetBits.step (w : V.mem n V.omega) (q : V.mem k n) (t : V.mem i k) :
    V.mem (V.succ i) n := by
  have o := ord_mem V.omega_ord w
  have a := ord_mem o q
  rcases ord_compare (ordinal_succ_native (ord_mem a t)) o with p|p
  · exact (no_self_at _ (sub_succ a t _ (p _ q))).elim
  exact p

theorem takeBits.offset (l : takeBits V x n a) (d : DropBit V x z)
    (q : V.mem k n) (w : V.mem n V.omega) :
    offsetBits V a k v ↔ takeBits V z k v := by
  simp only [offsetBits,exists_eq_left]
  have h (i) (t : V.mem i k) : V.mem (V.succ i) a ↔ V.mem i z :=
    (l.within (offsetBits.step w q t)).trans
      (d i (V.omega_ord.1 _ (V.omega_ord.1 _ w _ q) _ t)).symm
  exact ⟨fun g i => (g i).trans (and_congr_right (h i)),
    fun g i => (g i).trans (and_congr_right (fun t => (h i t).symm))⟩

end IU13B2.Dyadic.InternalTree.Loom
