import B2ExtendTestLogic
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


def freshSlots (V : ZFCModel.{0}) (m : V.obj) (r : Nat → V.obj) (k : Nat) :=
  ∃ q : Nat → V.obj, (∀ j, j < k → V.mem (q j) m) ∧
    (∀ j, j < k → ∀ i, q j ≠ r i) ∧ ∀ i j, i < j → j < k → q i ≠ q j

theorem freshSlots.narrow {h k : Nat} (e : freshSlots V m s h) (l : k ≤ h) :
    freshSlots V m s k := by
  obtain ⟨q,a,b,c⟩ := e
  exact ⟨q,fun _ i => a _ (lt_of_lt_of_le i l),fun _ i => b _ (lt_of_lt_of_le i l),
    fun _ _ i j => c _ _ i (lt_of_lt_of_le j l)⟩

theorem freshSlots.take {k : Nat} (e : freshSlots V m s (k+1)) :
    ∃ a, V.mem a m ∧ (∀ i, a ≠ s i) ∧ freshSlots V m (push a s) k := by
  obtain ⟨q,b,c,d⟩ := e
  refine ⟨q 0,b 0 (by omega),c 0 (by omega),fun i => q (i+1),fun i l => b _ (by omega),
    ?_,fun i j u v => d (i+1) (j+1) (by omega) (by omega)⟩
  rintro i l (_|n)
  · exact Ne.symm (d 0 (i+1) (by omega) (by omega))
  exact c (i+1) (by omega) n

def slotValues (V : ZFCModel.{0}) (r : Nat → V.obj) (s : V.obj) :=
  fun i => V.app s (r i)

theorem freshSlots.existsCol (l : V.mem i m) (r : ∀ j, V.mem (s j) m)
    (d : ∀ j, i ≠ s j) (g : V.Map a m X) (C : (Nat → V.obj) → Prop) :
    (∃ b, C (slotValues V (push i s) b) ∧ IU13B1.Large.column V m X a b i) ↔
      ∃ x, V.mem x X ∧ C (push x (slotValues V s a)) := by
  have eq {b} (h : IU13B1.Large.column V m X a b i) :
      slotValues V (push i s) b = push (V.app b i) (slotValues V s a) := by
    funext j
    cases j with
    | zero => rfl
    | succ j => exact (h.2.2 _ (r j) (Ne.symm (d j))).symm
  constructor
  · rintro ⟨b,u,h⟩
    exact ⟨_,(h.2.1.2 _ l).1,eq h ▸ u⟩
  rintro ⟨x,y,u⟩
  obtain ⟨b,t,w,q⟩ := Emb.change_at (a:=i) g y
  have h : IU13B1.Large.column V m X a b i := ⟨g,t,w⟩
  exact ⟨_,by rwa [eq h,q l],h⟩

end IU13B2.Dyadic.InternalTree.Loom
