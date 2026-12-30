import B2OwnClubRank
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


/-- A placement uses the same increasing map for every occurrence of a label. -/
structure blockPlacement (V : ZFCModel.{0}) (X J H : V.obj) : Prop where
  map : V.Map H X J
  order : ∀ x y, V.mem x X → V.mem y X → V.mem x y → V.mem (V.app H x) (V.app H y)

theorem orderedBlock.place (r : orderedBlock V V.omegaOne J f) (o : V.Ordinal κ)
    (u : V.sub X κ) (b : V.AtMost X V.omega) :
    ∃ H, blockPlacement V X J H := by
  obtain ⟨T,c,t,m,_,_,a⟩ := countable_order_segment o u b
  have s : V.sub T V.omegaOne := V.laws.omegaOne_spec.1.1.1 _ t
  have d : V.Map c X V.omegaOne := ⟨m.1,fun _ v => ⟨s _ (m.2 _ v).1,(m.2 _ v).2⟩⟩
  obtain ⟨_,p⟩ := V.cartesian X J
  obtain ⟨H,q,_,eq⟩ := internal_compose_graph d r.1 p
  have l x (v : V.mem x X) : V.app H x = V.app f (V.app c x) :=
    map_at q ((eq _ _).mpr ⟨_,(m.2 _ v).2,(r.1.2 _ (d.2 _ v).1).2⟩)
  refine ⟨H,q,?_⟩
  intro x y h k z
  rw [l _ h,l _ k]
  exact r.2.2 _ _ (d.2 _ h).1 (d.2 _ k).1 ((a _ _ h k).mpr z)

theorem blockPlacement.pull (p : blockPlacement V X J H) (r : risingTuple V n X z) :
    ∃ t, risingTuple V n J t ∧ shortComposite V z H t ∧ shortRealizes V n z H t := by
  obtain ⟨_,c⟩ := V.cartesian n J
  obtain ⟨t,m,_,e⟩ := internal_compose_graph r.1 p.map c
  have v : shortRealizes V n z H t := fun _ k =>
    map_at m ((e _ _).mpr ⟨_,(r.1.2 _ k).2,(p.map.2 _ (r.1.2 _ k).1).2⟩)
  refine ⟨t,⟨m,?_⟩,?_,v⟩
  · intro i j a b d
    rw [v _ a,v _ b]
    exact p.order _ _ (r.1.2 _ a).1 (r.1.2 _ b).1 (r.2 _ _ a b d)
  intro x
  constructor
  · intro y
    obtain ⟨k,u,rfl⟩ := m.1 _ y
    obtain ⟨w,a,b⟩ := (e _ _).mp (m.2 _ u).2
    exact ⟨k,w,_,rfl,a,b⟩
  rintro ⟨k,w,z,rfl,a,b⟩
  exact (e _ _).mpr ⟨w,a,b⟩

end IU13B2.Dyadic.InternalTree.Loom
