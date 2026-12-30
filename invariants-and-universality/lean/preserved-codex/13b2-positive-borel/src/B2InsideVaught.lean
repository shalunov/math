import B2InsideMany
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


theorem innerHull.witness (h : innerHull V X B) (φ : Formula)
    (s : Nat → V.obj) (w : ∀ i, V.mem (s i) B)
    (v : V.mem y X) (a : innerTruth V X φ (push y s)) :
    ∃ z, V.mem z B ∧ innerTruth V X φ (push z s) := by
  obtain ⟨n,e⟩ := innerWidth V φ
  have eq z := e X (push z s) (push z (paramValue V n s (s 0))) (by
    rintro (_|i) l
    · rfl
    exact (ite_eq_left (show i < n by omega)).symm)
  obtain ⟨z,t,g⟩ := h.many n φ s (fun i _ => w i) (w 0) v ((eq y).mp a)
  exact ⟨z,t,(eq z).mpr g⟩

structure innerIso (V : ZFCModel.{0}) (X B T f : V.obj)  : Prop extends innerHull V X B where
  map : V.Map f B T
  onto : V.Onto f B T
  inj : V.InjOn f B
  target : V.isTrans T
  mem : ∀ x y, V.mem x B → V.mem y B → (V.mem (V.app f x) (V.app f y) ↔ V.mem x y)

theorem innerIso.vaught (h : innerIso V X B T f) (φ : Formula)
    (s : Nat → V.obj) (w : ∀ i, V.mem (s i) B) :
    innerTruth V X φ s ↔ innerTruth V T φ (V.app f ∘ s) := by
  induction φ generalizing s with
  | bot => rfl
  | eq i j => exact ⟨congrArg _,h.inj _ _ (w i) (w j)⟩
  | mem i j => exact (h.mem _ _ (w i) (w j)).symm
  | imp _ _ p q => exact imp_congr (p _ w) (q _ w)
  | all φ ih =>
    have step x (a : V.mem x B) := ih (push x s) (by rintro (_|i); exact a; exact w i)
    have eq x : V.app f ∘ push x s = push (V.app f x) (V.app f ∘ s) := by
      funext i
      cases i <;> rfl
    simp only [innerTruth,sharpClassSat]
    constructor
    · intro u y v
      obtain ⟨x,a,rfl⟩ := h.onto _ v
      rw [← eq]
      exact (step x a).mp (u _ (h.sub _ a))
    intro u y v
    by_contra no
    obtain ⟨z,a,b⟩ := h.witness (.imp φ .bot) s w v no
    apply b
    apply (step z a).mpr
    rw [eq]
    exact u _ (h.map.2 _ a).1

end IU13B2.Dyadic.InternalTree.Loom
