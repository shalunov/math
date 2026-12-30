import B2TargetProduct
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

theorem tuplesBelow (p : V.Product V.omega κ T) (m : V.Map f n κ)
    (w : V.mem n V.omega) : V.mem f (V.power T) := by
  apply (V.laws.power_spec _ _).mpr
  intro z r
  obtain ⟨i,b,rfl⟩ := m.1 _ r
  exact (product_entry p _ _).mpr ⟨V.omega_ord.1 _ w _ b,(m.2 _ b).1⟩

theorem tuplesLow (v : levels V μ W) (h : Inaccessible V μ)
    (k : V.mem κ μ) (m : ∀ z, V.mem z K → ∃ n, V.mem n V.omega ∧ V.Map z n κ) :
    V.mem K (V.app W μ) := by
  obtain ⟨T,p⟩ := V.cartesian V.omega κ
  have o := v.ordinals h.1.1 (at_top _ _)
  apply rank_subset_mem v (rank_power_mem h v (column_product h v (o _ h.2.1) (o _ k) p))
  intro z r
  obtain ⟨_,u,f⟩ := m _ r
  exact tuplesBelow p f u

theorem targetSize (h : Inaccessible V μ) (v : levels V μ W) (sm : V.mem κ μ)
    (o : V.Ordinal ℓ) (late : V.mem μ ℓ)
    (m : ∀ z, V.mem z K → ∃ n, V.mem n V.omega ∧ V.Map z n κ)
    (p : V.Product K (V.power κ) P)
    (u : V.Product V.omega ℓ U) (t : V.Product (V.power U) (V.power P) T) :
    V.AtMost T (V.power ℓ) := by
  have kh := tuplesLow v h sm m
  have pk := rank_power_mem h v (v.ordinals h.1.1 (at_top _ _) _ sm)
  have pp := column_product h v kh pk p
  have ge := sub_bound (o.1 _ late)
  have ue := targetProduct h ge u (sub_bound (o.1 _ (o.1 _ late _ h.2.1))) (V.refl_bound ℓ)
  obtain ⟨f,fm,inj,onto⟩ := inaccessible_rank_enumeration h v
  obtain ⟨b,bm,ib,_⟩ := V.inverse fm inj onto
  have short : V.AtMost P μ := V.trans (sub_bound (v.trans h.1.1 (at_top _ _) _ pp)) ⟨b,bm,ib⟩
  exact targetProduct h (V.trans ge (into_power _ _)) t (power_mono ue)
    (power_mono (V.trans short ge))


end IU13B2.Dyadic.InternalTree.Loom
