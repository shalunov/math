import B2ChartProjection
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


/-- Full internal elementarity for every set stage in the one hull.
    The proof ranges over the model's least closed pairs of truth sets. -/
theorem chartOn.elementary (p : chartOn V f X π) (h : chartHull V P A T f)
    (xa : V.mem X A) : Elementary V (V.app f X) X π := by
  refine ⟨p.1,p.inj h,?_⟩
  intro n nw U B c d D E le a b au bb e
  have ba := h.rules.2.2.1 _ _ _ (h.nats _ nw) xa d
  obtain ⟨G,rel⟩ := chartRelation V A U B π
  have u : Closed V n (V.app f X) X U B G := by
    constructor
    · rintro i j iw jw R Y (⟨l,k⟩|⟨l,k⟩)
      · exact (rel _ _).mpr (p.atom h c d nw ba iw jw l k)
      · exact (rel _ _).mpr (p.atom h c d nw ba iw jw l k)
    · intro R Y ry K L x y
      have t := (rel _ _).mp ry
      refine (rel _ _).mpr ⟨fun _ m => ((x _).mp m).1,fun _ m => ((y _).mp m).1,
        h.rules.2.2.2.2.1 _ _ _ ba t.2.2.1 y,?_⟩
      intro u v z w m
      rw [x _,y _,t.2.2.2 _ _ z w m]
      simp only [z,w,true_and]
    · intro R Y K L ry kl I J x y
      have t := (rel _ _).mp ry
      have s := (rel _ _).mp kl
      refine (rel _ _).mpr ⟨fun _ m => t.1 _ ((x _).mp m).1,
        fun _ m => t.2.1 _ ((y _).mp m).1,
        h.rules.2.2.2.2.2.1 _ _ _ t.2.2.1 s.2.2.1 y,?_⟩
      intro u v z w m
      rw [x,y,t.2.2.2 _ _ z w m,s.2.2.2 _ _ z w m]
    intro i iw R Y ry K L x y
    exact (rel _ _).mpr (p.project h c d nw xa ba iw ((rel _ _).mp ry) x y)
  exact chartAgrees.eval p c d ((rel _ _).mp (le G u)) au bb e


end IU13B2.Dyadic.InternalTree.Loom
