import B2UpperRowsCalibration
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


theorem localMove.raisedLevel (a : localMove V δ W H κ ℓ θ R Y j A)
    (o : Inaccessible V σ) (v : levels V σ H') (e : A = V.app H' σ) (b : V.mem ℓ σ)
    (l : Inaccessible V ℓ) (t : stageTower V X)
    (c : subtreeCarrier V X T i κ ℓ I K Z P E F L q)
    (m : V.mem a.T T) : V.mem (V.app W ℓ) T ∧ stageLevel V T ℓ (V.app W ℓ) := by
  have y := a.inaccessibleExact v o e (o.1.1.1 _ b _ a.issuer.kell) l
  have d : V.sub (V.app W ℓ) T := fun _ z => c.target _ m _ (y.2.2.1 _ z)
  have g := (stageTower.shift c.arrow c.trans c.target c.owns.width).mp t
  have w := c.owns.width
  have u := c.arrow.ordinal_sub_image c.trans c.target w l.1.1
  have z := (c.arrow.1.2 _ w).1
  have wt : V.mem ℓ T := by
    rcases V.ord_compare l.1.1 (c.arrow.map_ordinal c.target w l.1.1) with k|k
    · have a' : ℓ = V.app i ℓ := V.laws.ext _ _ fun _ => ⟨u _,k _⟩
      exact (congrArg (fun x => V.mem x T) a').mpr z
    exact c.target _ z _ k
  obtain ⟨B,r,p,_⟩ := g _ wt l.1.1
  rw [p.agrees c.target d a.issuer.v a.issuer.h.1.1 a.issuer.ellδ] at r p
  exact ⟨r,p⟩

end IU13B2.Dyadic.InternalTree.Loom
