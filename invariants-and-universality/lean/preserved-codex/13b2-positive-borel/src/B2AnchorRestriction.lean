import B2AnchorPolicy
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



theorem seedReading.restrict (u : seedReading V i I E)
    (m : V.Map i Q T) (b : V.Map f A U) (r : ∀ x, V.mem x A → V.app f x = V.app i x)
    (y : V.Map E (V.power K) (V.power I)) (s' : V.sub (V.power K) A) :
    seedReading V f I E := by
  intro D B e
  obtain ⟨z,k,read⟩ := u _ _ e
  have a := s' _ (pair_domain y e).1
  refine ⟨_,(b.2 _ a).2,?_⟩
  rw [r _ a,map_at m k]
  exact read

structure seedBridge (V : ZFCModel.{0}) (A B f I K Z P E F : V.obj) : Prop where
  source : V.isTrans A
  target : V.isTrans B
  arrow : Elementary V A B f
  small : V.mem K A
  pairs : V.mem Z A
  product : V.Product K K Z
  labels : V.Product I I P
  cover : V.sub I (V.app f K)
  unary : V.Map E (V.power K) (V.power I)
  binary : V.Map F (V.power Z) (V.power P)
  first : seedReading V f I E
  second : seedReading V f P F

theorem returnCut.bridge {g : V.obj} (d : returnCut V A k ℓ i I K E F W q B f L g)
    (c : subtreeCarrier V Q T i k ℓ I K Z P E F W q) (h : Inaccessible V η)
    (v : levels V η H) (a : A = V.app H η) (m : V.mem k η)
    (u : V.Map E (V.power K) (V.power I)) (b : V.Map F (V.power Z) (V.power P))
    (e : seedReading V i I E) (z : seedReading V i P F) (s' : V.sub I (V.app i K)) :
    seedBridge V A B f I K Z P E F := by
  subst A
  have l := tuplesLow v h m (fun x => (c.owns.tuples x).mp)
  have y := column_product h v l l c.owns.src
  have tr := v.trans h.1.1 (at_top _ _)
  exact ⟨d.source,d.target,d.arrow,l,y,c.owns.src,c.owns.dst,by rwa [d.restriction _ l],
    u,b,e.restrict c.arrow.1 d.arrow.1 d.restriction u (tr _ (rank_power_mem h v l)),
    z.restrict c.arrow.1 d.arrow.1 d.restriction b (tr _ (rank_power_mem h v y))⟩


end IU13B2.Dyadic.InternalTree.Loom
