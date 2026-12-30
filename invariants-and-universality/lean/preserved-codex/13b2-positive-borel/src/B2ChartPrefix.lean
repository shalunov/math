import B2ChartLocations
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


theorem chartPath.prefix (a : chartPath V V.omega V.empty I k n p)
    (b : chartPath V V.omega V.empty I ℓ m q)
    (d : chartTree V L I J U F) (e : V.atPair I k ℓ) : V.mem n m ∧ V.sub p q := by
  obtain ⟨j,w⟩ := (b.2.2.2.2.2 _).mp (.inl rfl)
  have u i x (t : V.atPair p i x) : V.mem i j ∧ V.atPair q i x := by
    have r : V.atPair I x ℓ := by
      rcases (a.2.2.2.2.2 _).mpr ⟨_,t⟩ with rfl|c
      · exact e
      exact d.trans _ _ _ c e
    obtain ⟨l,h,g⟩ := b.before d w _ r
    exact (a.location b d t g).symm ▸ And.intro h g
  have nj : V.sub n j := fun _ z => (u _ _ (a.2.2.1.2 _ z).2).1
  have jm := (pair_domain b.2.2.1 w).1
  have jw := V.omega_ord.1 _ b.1 _ jm
  constructor
  · rcases V.omega_ord.2.2 _ _ a.1 jw with rfl|l|l
    · exact jm
    · exact (ord_mem V.omega_ord b.1).1 _ jm _ l
    exact (IU16410.not_self V _ (nj _ l)).elim
  intro t z
  obtain ⟨i,r,rfl⟩ := a.2.2.1.1 _ z
  exact (u _ _ (a.2.2.1.2 _ r).2).2

theorem chartPath.collapse (a : chartPath V V.omega V.empty I k n p)
    (c : chartPlaced V L I J U F P A T f) (kw : V.mem k V.omega) :
    chartPath V V.omega V.empty (V.app f I) k n p := by
  have u := c.hull
  obtain ⟨w,z,m,b,s,r⟩ := a
  refine ⟨w,z,m,b,fun i j x y ij ix jy => (u.order c.order (pair_domain m ix).2
    (pair_domain m jy).2).mpr (s _ _ _ _ ij ix jy),?_⟩
  intro i
  rw [← r]
  constructor
  · rintro (h|h)
    · exact .inl h
    have iw := V.omega_ord.1 _ kw _ (u.forward c.order c.tree.forward _ _ h)
    exact .inr ((u.order c.order iw kw).mp h)
  rintro (h|h)
  · exact .inl h
  have iw := V.omega_ord.1 _ kw _ (c.tree.forward _ _ h)
  exact .inr ((u.order c.order iw kw).mpr h)


end IU13B2.Dyadic.InternalTree.Loom
