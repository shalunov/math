import B2SegmentCopyActual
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


theorem rowLimit.function (r : rowLimit V θ H)
    (a : V.mem A (V.app H θ)) (b : V.mem B (V.app H θ)) (m : V.Map f A B) :
    V.mem f (V.app H θ) := by
  obtain ⟨P,e⟩ := V.cartesian A B
  apply rank_subset_mem r.levelsOk (r.product a b e)
  intro x h
  obtain ⟨y,t,rfl⟩ := m.1 _ h
  exact (product_entry e _ _).mpr ⟨t,(m.2 _ t).1⟩

theorem rowLimit.space (r : rowLimit V θ H)
    (a : V.mem A (V.app H θ)) (b : V.mem B (V.app H θ)) (m : IU13B1.Large.codes V A B U) :
    V.mem U (V.app H θ) := by
  obtain ⟨P,e⟩ := V.cartesian A B
  apply rank_subset_mem r.levelsOk (r.power (r.product a b e))
  intro f h
  apply (V.laws.power_spec _ _).mpr
  intro x u
  have g := (m _).mp h
  obtain ⟨y,t,rfl⟩ := g.1 _ u
  exact (product_entry e _ _).mpr ⟨t,(g.2 _ t).1⟩

theorem widthGuard.enlarge (r : rowLimit V θ H) (m : V.mem k (V.app H θ))
    (p : widthGuard V (V.app H θ) V.omega k) (X : V.obj) : widthGuard V X V.omega k := by
  have tx := r.levelsOk.trans r.ord (at_top _ _)
  refine ⟨p.1,?_⟩
  intro a i
  have u := tx _ m _ i
  have h := p.2 _ i
  refine ⟨fun _ _ t => h.1 _ (r.function u m t) t,?_⟩
  intro P _ b f _ g
  have l := rank_subset_mem r.levelsOk (r.power u)
    (show V.sub P (V.power a) from fun _ v => (V.laws.power_spec _ _).mpr (b _ v))
  exact h.2 _ l b _ (r.function m l g) g

end IU13B2.Dyadic.InternalTree.Loom
