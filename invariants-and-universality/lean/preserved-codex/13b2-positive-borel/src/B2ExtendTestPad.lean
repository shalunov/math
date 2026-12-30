import B2ExtendTestApply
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


def aboveSlots (V : ZFCModel.{0}) (n m : V.obj) (r : Nat → V.obj) (k : Nat) :=
  ∃ q : Nat → V.obj, (∀ j, j < k → V.mem (q j) m ∧ ¬V.mem (q j) n) ∧
    (∀ j, j < k → ∀ i, q j ≠ r i) ∧ ∀ i j, i < j → j < k → q i ≠ q j

theorem aboveSlots.narrow {h k : Nat} (e : aboveSlots V n m s h) (l : k ≤ h) :
    aboveSlots V n m s k := by
  obtain ⟨q,a,b,c⟩ := e
  exact ⟨q,fun _ i => a _ (lt_of_lt_of_le i l),fun _ i => b _ (lt_of_lt_of_le i l),
    fun _ _ i j => c _ _ i (lt_of_lt_of_le j l)⟩

theorem aboveSlots.take {k : Nat} (e : aboveSlots V n m s (k+1)) :
    ∃ a, (V.mem a m ∧ ¬V.mem a n) ∧ (∀ i, a ≠ s i) ∧ aboveSlots V n m (push a s) k := by
  obtain ⟨q,b,c,d⟩ := e
  refine ⟨q 0,b 0 (by omega),c 0 (by omega),fun i => q (i+1),fun i l => b _ (by omega),
    ?_,fun i j u v => d (i+1) (j+1) (by omega) (by omega)⟩
  rintro i l (_|n)
  · exact Ne.symm (d 0 (i+1) (by omega) (by omega))
  exact c (i+1) (by omega) n

theorem aboveSlots.fresh {k : Nat} (e : aboveSlots V n m s k)
    (f : ∀ j, V.mem (t j) n ∨ ∃ i, t j = s i) : freshSlots V m t k := by
  obtain ⟨q,b,c,d⟩ := e
  refine ⟨q,fun _ l => (b _ l).1,?_,d⟩
  intro j h i eq
  rcases f i with v|⟨l,v⟩
  · exact (b _ h).2 (eq.symm ▸ v)
  exact c _ h l (eq.trans v)

def paddedTest (V : ZFCModel.{0}) (n X Y : V.obj) (C D : (Nat → V.obj) → Prop) :=
  ∃ k, ∀ m U W H, testContext V m X Y U W H → V.sub n m →
    ∀ r, (∀ i, V.mem (r i) m ∧ ¬V.mem (r i) n) → aboveSlots V n m r k →
      rowAssertion V U W H (fun s => C (slotValues V r s)) (fun s => D (slotValues V r s))

end IU13B2.Dyadic.InternalTree.Loom
