import B2OwnPackingContext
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


theorem termReading.cons (c : termReading V U Z F X H t s)
    (a : wordSample V U Z F X H x b) :
    termReading V U Z F X H (push x t) (push b s) := by
  rintro (_|n)
  · exact a
  exact c n

theorem wordBook.pack (r : wordBook V κ J W U N Z F A)
    (op : actsOnWords V κ W A Q) (v : wordPairer V Q)
    (h : ∀ i, V.mem (t i) U) (n : Nat) :
    ∃ x, V.mem x U ∧ ∀ X H s, blockPlacement V X J H → termReading V U Z F X H t s →
      ∃ a, wordSample V U Z F X H x a ∧ stacked V s n a := by
  induction n generalizing t with
  | zero => exact ⟨_,h 0,fun _ _ _ _ c => ⟨_,c 0,True.intro⟩⟩
  | succ n ih =>
    obtain ⟨y,k,l⟩ := ih (t := fun i => t (i+1)) (fun i => h _)
    obtain ⟨z,w,f,g⟩ := r.operator op (h 0) k
    refine ⟨z,w,?_⟩
    intro X H s p c
    obtain ⟨a,u,b⟩ := l _ _ (fun i => s (i+1)) p (fun i => c (i+1))
    obtain ⟨d,e⟩ := r.towordSystem.sample p w (f _ (c 0).cover u.cover)
    exact ⟨d,e,_,v _ _ (g _ _ _ _ _ p (c 0) u e),b⟩

theorem wordBook.pick (r : wordBook V κ J W U N Z F A)
    (op : actsOnWords V κ W A Q) (v : wordPairer V Q)
    (h : ∀ i, V.mem (t i) U) {φ : Formula}
    (k : actsOnWords V κ W A R) (l : packedWitness V B R φ) :
    ∃ y, V.mem y U ∧ ∀ X H s, blockPlacement V X J H → termReading V U Z F X H t s →
      ∃ a, wordSample V U Z F X H y a ∧ V.mem a B ∧
        (sharpClassSat V.mem (fun i => V.mem i B) (push a s) φ →
          sharpClassSat V.mem (fun i => V.mem i B) s (.all φ)) := by
  obtain ⟨x,m,j⟩ := r.pack op v h (fieldCount φ)
  obtain ⟨y,w,f,g⟩ := r.operator k m m
  refine ⟨y,w,?_⟩
  intro X H s p c
  obtain ⟨a,u,b⟩ := j X H s p c
  obtain ⟨d,e⟩ := r.towordSystem.sample p w (f _ u.cover u.cover)
  obtain ⟨z,q⟩ := l _ _ (g _ _ _ _ _ p u u e)
  have read (i : V.obj) := stackedTruth.read (X := B) φ (Nat.le_succ _)
    (show stacked V (push i s) (fieldCount φ + 1) (V.ordered i a) from ⟨_,rfl,b⟩)
  exact ⟨_,e,z,fun l x k => (read _).mp (q ((read _).mpr l) x k)⟩

end IU13B2.Dyadic.InternalTree.Loom
