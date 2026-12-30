import B2RegularFoldInfinity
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


theorem regularClosure.lists (c : regularClosure V X V.omega) (a : V.isTrans X) : chartLists V X :=
  ⟨a,c.1,c.2.2.2.2.1,foldRange.ranges a c.2.2.2.2.2⟩

theorem regularClosure.shift (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (m : V.mem x X) : regularClosure V X V.omega ↔ regularClosure V Y V.omega := by
  have t := innerEmbedding.ofFull e a b
  have z : stageTower V X ↔ stageTower V Y := stageTower.shift e a b m
  have u : chartInsert V X ↔ chartInsert V Y :=
    e.transfer3 (chartInsert.form V) m m m
  have q : foldRange V X ↔ foldRange V Y := by
    have h : relativeTicket V (fun X _ => foldRange V X) := by
      unfold foldRange
      repeat' first | apply relativeTicket.some | apply relativeTicket.each | apply relativeTicket.atPair |
        apply relativeTicket.mem | apply relativeTicket.iff
    exact t.read h (V.env x) (fun _ => m)
  have g (w : V.mem V.omega X) :
      (foldLaw V X V.omega ↔ foldLaw V Y V.omega) ∧
      (foldCap V X V.omega ↔ foldCap V Y V.omega) := by
    have f : foldLaw V X V.omega ↔ foldLaw V Y (V.app j V.omega) :=
      t.read (foldLaw.ticket V) (V.env V.omega) (fun _ => w)
    have l : foldCap V X V.omega ↔ foldCap V Y (V.app j V.omega) :=
      t.read (foldCap.ticket V) (V.env V.omega) (fun _ => w)
    rw [(actual_selected_omega_fixed e a b w).1] at f l
    exact ⟨f,l⟩
  constructor
  · rintro ⟨w,d,c,s₁,i,r⟩
    exact ⟨(actual_selected_omega_fixed e a b w).1 ▸ (e.1.2 _ w).1,
      (g w).1.mp d,(g w).2.mp c,z.mp s₁,u.mp i,q.mp r⟩
  rintro ⟨w,d,c,s₁,i,r⟩
  have y := hasInductiveOrdinal.reflect e a b m w
  exact ⟨y,(g y).1.mpr d,(g y).2.mpr c,z.mpr s₁,u.mpr i,q.mpr r⟩

theorem segmentClosure.image (h : Inaccessible V κ) (v : levels V κ H)
    (e : Elementary V (V.app H κ) X i) (t : V.isTrans X) :
    segmentClosure V X V.omega := by
  have f := innerEmbedding.ofFull e (v.trans h.1.1 (at_top _ _)) t
  have w := rank_omega_mem h v
  have z : segmentClosure V X (V.app i V.omega) :=
    (f.read (segmentClosure.ticket V) (V.env V.omega) (fun _ => w)).mp (segmentClosure.rank h v)
  rwa [(actual_selected_omega_fixed e f.tx t w).1] at z

end IU13B2.Dyadic.InternalTree.Loom
