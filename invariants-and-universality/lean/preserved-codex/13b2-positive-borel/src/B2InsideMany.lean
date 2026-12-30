import B2InsideUnpack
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


structure innerHull (V : ZFCModel.{0}) (X B : V.obj) : Prop where
  sub : V.sub B X
  trans : V.isTrans X
  pairs : ∀ x y, V.mem x B → V.mem y B → V.mem (V.pair x y) B
  hit : innerHit V X B

theorem innerHull.many (h : innerHull V X B) (n : Nat) (φ : Formula)
    (s : Nat → V.obj) (w : ∀ i, i < n → V.mem (s i) B) (d₀ : V.mem d B)
    (v : V.mem y X) (a : innerTruth V X φ (push y (paramValue V n s d))) :
    ∃ z, V.mem z B ∧ innerTruth V X φ (push z (paramValue V n s d)) := by
  induction n generalizing d φ with
  | zero =>
    have eq : paramValue V 0 s d = V.env d := by funext i; simp [paramValue,env]
    rw [eq] at a ⊢
    exact h.hit φ d d₀ y v a
  | succ n ih =>
    obtain ⟨ψ,e⟩ := innerUnpack V n φ
    have p := w n (Nat.lt_succ_self _)
    have u := h.pairs _ _ (h.pairs _ _ p p) (h.pairs _ _ p d₀)
    have q : ∀ i, i < n → V.mem (s i) B := fun _ l => w _ (Nat.lt_succ_of_lt l)
    have eq z := e X h.trans s d z (fun i l => h.sub _ (q i l)) (h.sub _ u)
    obtain ⟨z,t,g⟩ := ih ψ q u ((eq y v).mpr a)
    exact ⟨z,t,(eq z (h.sub _ t)).mp g⟩

theorem innerWidth (V : ZFCModel.{0}) (φ : Formula) : ∃ n : Nat, ∀ X s t,
    (∀ i, i < n → s i = t i) → (innerTruth V X φ s ↔ innerTruth V X φ t) := by
  induction φ with
  | bot => exact ⟨0,fun _ _ _ _ => Iff.rfl⟩
  | eq i j | mem i j =>
    refine ⟨i+j+1,?_⟩
    intro X s t u
    simp only [innerTruth,sharpClassSat,u i (by omega),u j (by omega)]
  | imp _ _ p q =>
    obtain ⟨i,u⟩ := p
    obtain ⟨j,v⟩ := q
    exact ⟨i+j,fun X s t e => imp_congr (u X s t (fun k w => e k (by omega)))
      (v X s t (fun k w => e k (by omega)))⟩
  | all _ p =>
    obtain ⟨i,u⟩ := p
    refine ⟨i,?_⟩
    intro X s t e
    simp only [innerTruth,sharpClassSat]
    refine forall_congr' (fun x => imp_congr Iff.rfl (u X _ _ ?_))
    rintro (_|k) w
    · rfl
    exact e k (by omega)

end IU13B2.Dyadic.InternalTree.Loom
