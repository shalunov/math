import B2ChartRecords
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


/-- A common set bound for the attempts with *different* targets.
    This enables a single internal selection over all of omega. -/
theorem chartRecord.bound {I' J' : V.obj} (e : chartEnum V L' T E)
    (l : V.Map L V.omega U) :
    ∃ B, ∀ k t, V.mem k V.omega →
      chartRecord V V.omega V.empty I J L I' J' E π R k t → V.mem t B := by
  obtain ⟨X,x⟩ := V.cartesian T (V.sUnion U)
  obtain ⟨Y,y⟩ := V.cartesian V.omega (V.power X)
  obtain ⟨Z,z⟩ := V.cartesian V.omega V.omega
  obtain ⟨D,d⟩ := V.cartesian (V.power Z) (V.power Y)
  obtain ⟨B,b⟩ := V.cartesian V.omega D
  refine ⟨B,?_⟩
  rintro k t kw ⟨n,p,g,a,j,ρ,Q,c,rfl,rfl,path,_,_,qq,_,node,_⟩
  have r := actual_attempt_shape_rows node (show AttemptShape V _ n p g from ⟨_,rfl,rfl⟩)
  have m := path.2.2.1
  refine (b _).mpr ⟨_,_,path.1,(d _).mpr ⟨_,_,(V.laws.power_spec _ _).mpr ?_,
    (V.laws.power_spec _ _).mpr ?_,rfl⟩,rfl⟩
  · intro t u
    obtain ⟨i,v,rfl⟩ := m.1 _ u
    exact (z _).mpr ⟨_,_,V.omega_ord.1 _ path.1 _ v,(m.2 _ v).1,rfl⟩
  have row i σ (s : V.atPair g i σ) : V.mem (V.ordered i σ) Y := by
    obtain ⟨a₁,H,a₂,w,v⟩ := r.2.2.1 _ _ s
    have iw := e.index _ _ a₂
    refine (y _).mpr ⟨_,_,iw,(V.laws.power_spec _ _).mpr ?_,rfl⟩
    intro t u
    obtain ⟨j,jh,rfl⟩ := v.1.map.1 _ u
    obtain ⟨k,_,z⟩ := (w _).mp jh
    rw [← map_at e.1.choose_spec a₂] at z
    have jx := (e.2 _ iw).1 _ (pair_domain (e.2 _ iw).2.1 z).2
    exact (x _).mpr ⟨_,_,jx,(V.laws.union_spec _ _).mpr
      ⟨_,(pair_domain l qq).2,(v.1.map.2 _ jh).1⟩,rfl⟩
  obtain ⟨u,v,s,a₁,eq,eq',_,_,_,_,_,_,_,entries,_⟩ := node
  obtain ⟨_,ha⟩ := ordered_inj (M := V) eq
  rw [eq'] at ha
  obtain ⟨_,rfl⟩ := ordered_inj (M := V) ha
  intro t v'
  obtain ⟨i,σ,rfl⟩ := entries _ v'
  exact row _ _ v'


end IU13B2.Dyadic.InternalTree.Loom
