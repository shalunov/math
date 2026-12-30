import B2TowerExclusion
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

/-- Every family of subsets of a bounded initial segment. -/
def doubleSmall (V : ZFCModel.{0}) (X κ A : V.obj) :=
  ∀ i, V.mem i X → ∀ y, V.mem y X → V.mem i κ →
    (∀ x, V.mem x X → V.mem x y → ∀ a, V.mem a X → V.mem a x → V.mem a i) → V.mem y A

theorem doubleSmall.form (V : ZFCModel.{0}) :
    Adm V (fun X s => doubleSmall V X (s 0) (s 1)) := by
  have h := ((Emb.member V 5 4).imp (Emb.member V 5 2)).all 5
  have t := ((Emb.member V 4 3).imp h).all 4
  refine ((((Emb.member V 2 0).imp (t.imp (Emb.member V 3 1))).all 3).all 2).congr ?_
  intro X s
  simp (disch := decide) only [doubleSmall,Function.update_self,Function.update_of_ne]

theorem issuedEdge.lowFamilies (a : issuedEdge V A T f)
    (h : Inaccessible V a.κ) (v : levels V a.κ W) :
    V.sub (V.power (V.power a.ℓ)) (V.app a.j (V.app W a.κ)) := by
  have u := a.issuer
  have low := issuer_below u
  have tr := u.r.trans u.θo (at_top _ _)
  have k := low _ (u.v.ordinals u.h.1.1 (at_top _ _) _ u.kδ)
  have z := column_level u.v u.kδ
  rw [u.v.agree v u.h.1.1 (below_top u.kδ) (at_top _ _)] at z
  have start : doubleSmall V (V.app a.R a.θ) a.κ (V.app W a.κ) := by
    intro i _ y yx ik b
    have p := rank_power_mem h v (v.ordinals h.1.1 (at_top _ _) _ ik)
    apply rank_subset_mem v p
    intro x xy
    have xx := tr _ yx _ xy
    exact (V.laws.power_spec _ _).mpr (fun _ q => b _ xx xy _ (tr _ xx _ q) q)
  have g : doubleSmall V a.Y (V.app a.j a.κ) (V.app a.j (V.app W a.κ)) :=
    (u.el.transfer3 (doubleSmall.form V) k (low _ z) k).mp start
  have jo := u.el.map_ordinal u.ty k h.1.1
  have le := jo.1 _ u.jump _ (below_top (below_top (at_top V a.ℓ)))
  intro y m
  have yy := u.ty _ (u.el.1.2 _ (low _ (rank_power_mem u.h u.v
    (rank_power_mem u.h u.v (u.v.ordinals u.h.1.1 (at_top _ _) _ u.kδ))))).1 _ (a.powersIn.2 _ m)
  apply g _ (u.ty _ (u.el.1.2 _ k).1 _ le) _ yy le
  exact fun _ _ xy _ _ ax => (V.laws.power_spec _ _).mp ((V.laws.power_spec _ _).mp m _ xy) _ ax


end IU13B2.Dyadic.InternalTree.Loom
