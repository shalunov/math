import B2SpanBoundOmission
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


variable {g₀ M₀ h₀ Z₃ : V.obj}
variable {r₀' : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H η)}
variable {t' : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H σ)}
variable {r' : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H ρ)}


/-- This excludes the external binary table on a later move out of T.
It says nothing against the map on subsets internal to T. -/
theorem rootedAction.noGlobalTable (a : rootedAction r₀' D T i')
    (l : Woodin V δ) (wide : ampleCarrier V δ a₀.H D)
    (e : Inaccessible V η) (ed : V.mem η δ) (ke : V.mem κ η) (el : V.mem η ℓ)
    (z : V.Ordinal κ') (after : V.mem ℓ κ')
    (owner : subtreeOwner V T κ' ℓ' I K E P F N)
    (bridge : seedBridge V A B j I K E P F N) : False := by
  obtain ⟨R,r⟩ := V.cartesian r₀'.I r₀'.I
  obtain ⟨U,s,h⟩ := a.omission l wide e ed ke el r
  obtain ⟨_,_,_,_,_,_,_,_,arr,_⟩ := a
  have small : V.sub r₀'.I K := by
    intro x b
    obtain ⟨n,t,m⟩ := ((r₀'.edge.labels _).mp b).1
    exact (owner.tuples _).mpr ⟨_,t,fixedMapUp (z.1 _ after) m.map⟩
  have sub : V.sub U E := by
    intro x b
    obtain ⟨y,z,t,v,rfl⟩ := (r _).mp (s _ b)
    exact (product_entry owner.src _ _).mpr ⟨small _ t,small _ v⟩
  have u := (bridge.binary.2 _ ((V.laws.power_spec _ _).mpr sub)).2
  exact h (sharp_ambient_ordered_mem_fields arr.target (arr.target _ owner.binary.owns _ u)).1

end IU13B2.Dyadic.InternalTree.Loom
