import B2FoldTruthCap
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


theorem foldCap.image (h : Inaccessible V η) (v : levels V η H)
    (e : Elementary V (V.app H η) X i) (t : V.isTrans X) : foldCap V X V.omega := by
  have f := innerEmbedding.ofFull e (v.trans h.1.1 (at_top _ _)) t
  have w := rank_omega_mem h v
  have z : foldCap V X (V.app i V.omega) :=
    (f.read (foldCap.ticket V) (V.env V.omega) (fun _ => w)).mp (foldCap.rank h v)
  rwa [(actual_selected_omega_fixed e f.tx t w).1] at z

theorem foldCap.lower (e : Elementary V T T' j) (a : V.isTrans T) (b : V.isTrans T')
    (x : V.mem V.omega T) (m : V.mem k T) (w : Inaccessible V (V.app j k)) :
    V.Ordinal k ∧ widthGuard V T V.omega k := by
  have r := innerEmbedding.ofFull e a b
  have d : relativeTicket V (fun _ s => V.Ordinal (s 0)) :=
    relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  have v : widthGuard V T' (V.app j V.omega) (V.app j k) := by
    rw [(actual_selected_omega_fixed e a b x).1]
    exact widthGuard.down w T'
  exact ⟨(r.read d (V.env k) (fun _ => m)).mpr w.1.1,
    (r.read (widthGuard.ticket V 0 1) (push V.omega (V.env k))
      (by rintro (_|n); exact x; exact m)).mpr v⟩

theorem foldCap.placed (e : Elementary V T T' j) (a : V.isTrans T) (b : V.isTrans T')
    (m : V.mem k T) (z : V.mem Z T) (q : V.mem Q T) (s' : stageLevel V T k Q)
    (d : stageTower V T') (u : V.mem α T') (o : V.Ordinal α)
    (y : stageLevel V T' α (V.app j Z)) (l : V.mem (V.app j k) α) :
    V.mem Q Z ∧ V.mem k Z := by
  exact ⟨(e.mem_iff q z).mp (d.compare u o (e.1.2 _ z).1 y l (e.1.2 _ q).1
    ((stageLevel.image e a b m q).mp s')),
    (e.mem_iff m z).mp (y.ordinalSub o b u _ l)⟩

end IU13B2.Dyadic.InternalTree.Loom
