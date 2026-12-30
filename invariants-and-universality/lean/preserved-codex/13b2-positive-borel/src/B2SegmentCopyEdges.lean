import B2SegmentCopyIntersect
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


theorem segmentTower.shift (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (m : V.mem V.omega X) : segmentTower V X V.omega ↔ segmentTower V Y V.omega := by
  have p : segmentTower V X V.omega ↔ segmentTower V Y (V.app j V.omega) :=
    (innerEmbedding.ofFull e a b).read (segmentTower.ticket V) (V.env V.omega) (fun _ => m)
  rwa [(actual_selected_omega_fixed e a b m).1] at p

variable {s₁ : returnData V} {p' : V.obj}

theorem returnData.across (e : s₁.edge Y A k w T i W p) (e' : s₁.edge X A k w T' i' W' p')
    (r : sharedRank V Y T w) (d : s₁.base A k w) (o : Inaccessible V η)
    (a : V.mem A Y) (a' : V.mem A X) (v : V.mem η Y) (v' : V.mem η X)
    (l : stageLevel V Y η A) (l' : stageLevel V X η A)
    (z : segmentTower V Y V.omega) (s : segmentTower V X V.omega)
    (t : stageTower V X) (m : V.mem k A) :
    sharedRank V Y T' w := by
  obtain ⟨b,c,u,g,h,q⟩ := e.2.segment e.1.arrow e.1.trans e.1.target a v o l
  obtain ⟨b',c',u',g',h',q'⟩ := e'.2.segment e'.1.arrow e'.1.trans e'.1.target a' v' o l'
  have wt := e.1.trans _ v _ o.2.1
  have wt' := e'.1.trans _ v' _ o.2.1
  exact r.across d.ordinal ((segmentTower.shift e.1.arrow e.1.trans e.1.target wt).mp z)
    ((segmentTower.shift e'.1.arrow e'.1.trans e'.1.target wt').mp s)
    b c u g b' c' u' g' h q h' q' (lowCopy.width d m) e'.1.target
    ((stageTower.shift e'.1.arrow e'.1.trans e'.1.target a').mp t)

end IU13B2.Dyadic.InternalTree.Loom
