import B2TowerFixed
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

theorem issuedEdge.powersIn (a : issuedEdge V A T f) :
    V.sub (V.power a.ℓ) (V.app a.j (V.power a.κ)) ∧
    V.sub (V.power (V.power a.ℓ)) (V.app a.j (V.power (V.power a.κ))) := by
  have u := a.issuer
  have z := u.h.1.1
  have v := u.v
  have k := v.ordinals z (at_top _ _) _ u.kδ
  have p := rank_power_mem u.h v k
  have b := issuer_below u
  have tr := u.r.trans u.θo (at_top _ _)
  have jo := u.el.map_ordinal u.ty (b _ k) (ord_mem z u.kδ)
  have c := inaccessible_no_last_rank u.h
  have l := u.ellδ
  have top : V.mem (supportCutoff a.ℓ) (V.succ a.θ) :=
    below_top (u.θo.1 _ u.δθ _ (c _ (c _ (c _ l))))
  have below : V.sub a.ℓ (V.app a.j a.κ) :=
    jo.1 _ (jo.1 _ u.jump _ (below_top (below_top (at_top _ _))))
  have low := below_top (u.θo.1 _ u.δθ _ l)
  have mid := below_top (u.θo.1 _ u.δθ _ (c _ l))
  have high := below_top (u.θo.1 _ u.δθ _ (c _ (c _ l)))
  have first (x) (h : V.mem x (V.power a.ℓ)) : V.mem x (V.app a.R (V.succ a.ℓ)) :=
    (u.r.2 _ mid _).mpr ⟨_,at_top _ _,fun _ g =>
      u.r.ordinals u.θo low _ ((V.laws.power_spec _ _).mp h _ g)⟩
  have small : V.sub (V.power a.ℓ) (V.app a.j (V.power a.κ)) := by
    intro x h
    have xY := u.inside _ (u.r.mono u.θo top (below_top (at_top _ _)) _ (first x h))
    exact (rankSubsetCell.image u.el tr u.ty (b _ k) (b _ p) xY).mpr
      (fun _ g => below _ ((V.laws.power_spec _ _).mp h _ g))
  refine ⟨small,?_⟩
  intro y h
  have y₀ := (u.r.2 _ high y).mpr ⟨_,at_top _ _,fun _ g =>
    first _ ((V.laws.power_spec _ _).mp h _ g)⟩
  have yY := u.inside _ (u.r.mono u.θo top (at_top _ _) _ y₀)
  exact (rankSubsetCell.image u.el tr u.ty (b _ p) (b _ (rank_power_mem u.h v p)) yY).mpr
    (fun _ g => small _ ((V.laws.power_spec _ _).mp h _ g))

theorem issuedEdge.pullTarget (a : issuedEdge V A T f) (b : issuedEdge V T X q)
    (ta : V.isTrans A) (old : V.mem (V.power (V.power a.κ)) A) (wide : V.mem a.ℓ b.κ)
    (eq : V.app b.j T = V.app a.j A) : V.sub (V.power (V.power a.ℓ)) T := by
  have u := a.issuer
  have v := b.issuer
  have ax := issuer_below u _ u.ax
  have tr := u.r.trans u.θo (at_top _ _)
  have pd := (u.el.mem_iff (tr _ ax _ old) ax).mpr old
  have low := b.lowFixed wide
  intro x m
  apply (v.el.mem_iff (low.1 _ m) (issuer_below v _ v.ax)).mp
  rw [eq,low.2 _ m]
  exact (u.el.map_trans u.ty ax ta) _ pd _ (a.powersIn.2 _ m)


end IU13B2.Dyadic.InternalTree.Loom
