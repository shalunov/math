import B2TargetPower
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

theorem issuedEdge.lowFixed (a : issuedEdge V A T f) (u : V.mem ℓ a.κ) :
    V.sub (V.power (V.power ℓ)) (V.app a.R a.θ) ∧
    ∀ x, V.mem x (V.power (V.power ℓ)) → V.app a.j x = x := by
  have j₀ := a.issuer
  have o := (ord_mem j₀.h.1.1 j₀.kδ).1
  have l := j₀.v.ordinals j₀.h.1.1 (at_top _ _) _ (j₀.h.1.1.1 _ j₀.kδ _ u)
  have p := rank_power_mem j₀.h j₀.v l
  have q := rank_power_mem j₀.h j₀.v p
  have tr := j₀.r.trans j₀.θo (at_top _ _)
  have b := issuer_below j₀
  have fix {x} (r : V.mem x (V.power ℓ)) := rankSubsetCell.fixed j₀.el tr j₀.ty (b _ l) (b _ p)
    (fun _ v => j₀.fixed _ (o _ u _ v)) (j₀.fixed _ u) r
  have eq : V.app a.j (V.power ℓ) = V.power ℓ := by
    apply V.laws.ext
    intro y
    constructor
    · intro r
      have z := rankSubsetCell.image j₀.el tr j₀.ty (b _ l) (b _ p)
        (j₀.ty _ (j₀.el.1.2 _ (b _ p)).1 _ r)
      rw [z,j₀.fixed _ u] at r
      exact (V.laws.power_spec _ _).mpr r
    intro r
    have z := (j₀.el.mem_iff (tr _ (b _ p) _ r) (b _ p)).mpr r
    rwa [fix r] at z
  exact ⟨tr _ (b _ q),fun _ r => rankSubsetCell.fixed j₀.el tr j₀.ty (b _ p) (b _ q)
    (fun _ v => fix v) eq r⟩


end IU13B2.Dyadic.InternalTree.Loom
