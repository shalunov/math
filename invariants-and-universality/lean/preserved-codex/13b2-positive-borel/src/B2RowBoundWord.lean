import B2RowBoundRead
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


variable {D₀ : returnData V}
theorem returnData.edge.readWord
    (a : D₀.edge U (V.app H η) μ w B i K q)
    (v₀ : levels V δ H) (o : V.Ordinal δ) (b₁ : V.mem η δ)
    (m : V.mem μ η) (h : Inaccessible V μ)
    (tx : V.mem X U) (xx₀ : V.mem ξ U)
    (nw : V.mem n V.omega) (mp : V.Map f n ξ) (lu : V.sub u n) (lv : V.sub v n)
    (hit : V.mem (V.ordered n (V.ordered u (V.ordered v f))) X) :
    V.Map (V.app i f) n (V.app i ξ) ∧
    V.mem (V.ordered n (V.ordered u (V.ordered v (V.app i f)))) (V.app i X) ∧
    ∀ k, V.mem k n → V.app (V.app i f) k = V.app i (V.app f k) := by
  have e := a.1.arrow
  have t := a.1.trans
  have z := a.1.target
  have y := t _ tx _ hit
  obtain ⟨na,p⟩ := sharp_ambient_ordered_mem_fields t y
  obtain ⟨_,r⟩ := sharp_ambient_ordered_mem_fields t p
  have fm := (sharp_ambient_ordered_mem_fields t r).2
  have md := o.1 _ b₁ _ m
  obtain ⟨H₁,g₁⟩ := v₀.restrict o md
  have eq := v₀.agree g₁ o (below_top md) (at_top _ _)
  have low := g₁.trans h.1.1 (at_top _ _) _ (rank_omega_mem h g₁) _ nw
  have small : ∀ x, V.mem x (V.app H₁ μ) → V.app i x = x :=
    fun _ g => a.fixedColumn v₀ o b₁ m h _ (eq.symm ▸ g)
  let env := push f (push n (fun _ => ξ))
  have ok : ∀ k, V.mem (env k) U := by
    rintro (_|_|k)
    · exact fm
    · exact na
    exact xx₀
  have map : V.Map (V.app i f) (V.app i n) (V.app i ξ) :=
    ((relativeTicket.map V 0 1 2).move (s:=env) e t z 3 fm (fun k _ => ok k)).mp mp
  rw [small _ low] at map
  have y' := (e.mem_iff y tx).mpr hit
  rw [e.ordered t z y,e.ordered t z p,e.ordered t z r,small _ low,
    small _ (rank_subset_mem g₁ low lu),small _ (rank_subset_mem g₁ low lv)] at y'
  refine ⟨map,y',?_⟩
  intro k d
  have w := (mp.2 _ d).2
  have ap := (e.atPair_iff t z fm (t _ fm _ w)).mpr w
  rw [small _ (g₁.trans h.1.1 (at_top _ _) _ low _ d)] at ap
  exact map_at map ap

end IU13B2.Dyadic.InternalTree.Loom
