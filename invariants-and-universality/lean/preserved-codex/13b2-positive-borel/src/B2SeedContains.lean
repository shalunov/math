import B2MountedChildren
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

theorem issuedEdge.containsCritical (a : issuedEdge V A T f) (ta : V.isTrans A)
    (cl : seedClosed V a.κ A) : V.sub a.κ A := by
  have z := V.laws.infinity.1.1
  have n := V.laws.infinity.1.2 _ z
  have h := a.issuer.h
  have v := a.issuer.v
  have b := v.ordinals h.1.1 (at_top _ _)
  obtain ⟨P,p⟩ := V.cartesian (V.succ V.empty) a.κ
  obtain ⟨D,_,_,codes⟩ := actual_bounded_extender_function_stock v h p
    (column_product h v (b _ (h.1.1.1 _ h.2.1 _ n)) (b _ a.issuer.kδ) p)
  intro x m
  obtain ⟨g,r⟩ := intrinsic_seed_constant_map (D := V.succ V.empty) m
  have ga := (cl _ _ n codes).1 _ ((codes _).mpr r.1.map)
  have pair := ta _ ga _ (r.2 _ (at_top _ _))
  have xy := ta _ pair _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact ta _ xy _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))


end IU13B2.Dyadic.InternalTree.Loom
