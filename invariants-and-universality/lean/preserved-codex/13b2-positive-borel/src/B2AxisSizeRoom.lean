import B2AxisSizeAbove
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


structure regularRoom (V : ZFCModel.{0}) (κ H η : V.obj) : Prop where
  rank : rowLimit V κ H
  cf : V.Cofinality κ κ
  lower : V.mem η κ
  infinite : V.mem V.omega η
  regular : V.Cofinality η η
  space : ¬ V.AtMost κ (V.app H η)

theorem regularRoom.target (h : regularRoom V κ H η) :
    rowLimit V η (Classical.choose (h.rank.levelsOk.restrict h.rank.ord h.lower)) ∧
    chartBase V (V.app H η) := by
  have v := h.rank.levelsOk
  have l := (v.restrict h.rank.ord h.lower).choose_spec
  rw [v.agree l h.rank.ord (below_top h.lower) (at_top _ _)]
  exact ⟨rowLimit.card h.regular.1 l h.infinite,chartBase.regular h.infinite h.regular l⟩

theorem regularRoom.above (o : V.Ordinal β) (w : V.mem V.omega β) :
    ∃ κ H η, regularRoom V κ H η ∧ V.mem β η := by
  obtain ⟨_,η,k,_,_,r,q⟩ := fixedRegularBoundary o w
  have t := Fragment.regular k r
  have a := t.1.1
  have we := a.1 _ q _ w
  obtain ⟨Y,y⟩ := levels.exists_of_ordinal a
  obtain ⟨χ,l,c,no⟩ := rank_ceiling V (V.app Y η)
  have sub : V.sub (V.app Y η) (V.power (V.app Y η)) :=
    fun _ z => (V.laws.power_spec _ _).mpr (y.trans a (at_top _ _) _ z)
  have bar : ¬V.AtMost χ (V.app Y η) := fun u => no (ZFCModel.trans u (sub_bound sub))
  have p := (V.ord_compare a l).resolve_left (fun d =>
    bar (sub_bound (fun _ b => y.ordinals a (at_top _ _) _ (d _ b))))
  obtain ⟨_,κ,k₁,_,_,s,m⟩ := fixedRegularBoundary l (l.1 _ p _ we)
  have g := Fragment.regular k₁ s
  have u := g.1.1
  have b := u.1 _ m _ p
  obtain ⟨H,v⟩ := levels.exists_of_ordinal u
  refine ⟨_,_,_,⟨rowLimit.card g.1 v (u.1 _ b _ we),g,b,we,t,?_⟩,q⟩
  rw [v.agree y u (below_top b) (at_top _ _)]
  exact fun z => bar (ZFCModel.trans (sub_bound (u.1 _ m)) z)

end IU13B2.Dyadic.InternalTree.Loom
