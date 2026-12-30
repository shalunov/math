import B2SegmentCopyTower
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


theorem segmentTower.image (h : Inaccessible V η) (v : levels V η H)
    (e : Elementary V (V.app H η) X i) (t : V.isTrans X) : segmentTower V X V.omega := by
  have f := innerEmbedding.ofFull e (v.trans h.1.1 (at_top _ _)) t
  have w := rank_omega_mem h v
  have z : segmentTower V X (V.app i V.omega) :=
    (f.read (segmentTower.ticket V) (V.env V.omega) (fun _ => w)).mp (segmentTower.rank h v)
  rwa [(actual_selected_omega_fixed e f.tx t w).1] at z

theorem stageTower.fixedRank (e : Elementary V Y Z π) (a : V.isTrans Y) (b : V.isTrans Z)
    (s₁ : stageTower V Z) (m : V.mem k Y) (o : V.Ordinal k) (eq : V.app π k = k)
    (z : V.mem Q Z) (l : stageLevel V Z k Q)
    (c : V.sub Q Y) (f₀ : ∀ x, V.mem x Q → V.app π x = x) :
    V.mem Q Y ∧ stageLevel V Y k Q ∧ V.app π Q = Q := by
  obtain ⟨C,u,v,_⟩ := ((stageTower.shift e a b m).mpr s₁) _ m o
  have p := (stageLevel.image e a b m u).mp v
  rw [eq] at p
  have im := s₁.unique (eq ▸ (e.1.2 _ m).1) o (e.1.2 _ u).1 p z l
  have id : C = Q := by
    apply V.laws.ext
    intro x
    constructor
    · intro h
      have q := (e.mem_iff (a _ u _ h) u).mpr h
      rw [im] at q
      rwa [← e.2.1 _ _ (c _ q) (a _ u _ h) (f₀ _ q)] 
    intro h
    exact (e.mem_iff (c _ h) u).mp (by rwa [f₀ _ h,im])
  subst C
  exact ⟨u,v,im⟩

end IU13B2.Dyadic.InternalTree.Loom
