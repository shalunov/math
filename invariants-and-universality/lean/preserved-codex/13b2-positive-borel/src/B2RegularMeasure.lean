import B2RegularScale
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



theorem fixedMeasure.regularize (u : fixedMeasure V (V.app H κ) D Z θ r)
    (h : Inaccessible V κ) (v : levels V κ H) (b : V.mem β κ) :
    ∃ χ m, fixedMeasure V (V.app H κ) D Z χ m ∧
      ∀ x, V.mem x D → V.mem β (V.app m x) ∧ V.Cofinality (V.app m x) (V.app m x) := by
  have i : V.mem θ κ := by
    obtain ⟨a,x,e⟩ := rank_member_small h v u.height
    exact (V.ord_compare u.ordinal h.1.1).resolve_left (fun s =>
      smaller h.1 x (ZFCModel.trans (sub_bound s) e))
  obtain ⟨g,z,e,t⟩ := regularScale h v b
  obtain ⟨g',w,y⟩ := chartRestrict z (h.1.1.1 _ i) (fun _ m => m)
  obtain ⟨m,l,s'⟩ := transportGraph.total w u.rank
  have eq : ∀ x, V.mem x D → V.app m x = V.app g (V.app r x) := by
    intro x q
    rw [← y _ (u.rank.2 _ q).1]
    exact map_at l ((s' _ _).mpr ⟨_,(u.rank.2 _ q).2,(w.2 _ (u.rank.2 _ q).1).2⟩)
  have p : V.Map m D (V.app g θ) := by
    refine ⟨l.1,fun x q => ⟨?_,(l.2 _ q).2⟩⟩
    rw [eq x q]
    exact t _ _ (u.rank.2 _ q).1 i
  have d := (z.2 _ i).1
  have o := v.ordinals h.1.1 (at_top _ _) _ d
  refine ⟨_,_,⟨u.nodes,u.relation,o,rank_map_mem h v u.nodes o p,ord_mem h.1.1 d,p,u.order,?_⟩,?_⟩
  · intro x a c y' a' c' edge
    have x' := (pair_domain p c).1
    have y₀ := (pair_domain p c').1
    rw [← map_at p c,← map_at p c',eq _ x',eq _ y₀]
    exact t _ _ (u.down _ _ (u.rank.2 _ x').2 _ _ (u.rank.2 _ y₀).2 edge)
      (h.1.1.1 _ i _ (u.rank.2 _ y₀).1)
  intro x q
  rw [eq _ q]
  exact e _ (h.1.1.1 _ i _ (u.rank.2 _ q).1)


end IU13B2.Dyadic.InternalTree.Loom
