import B2ChartRoot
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


def chartEnum (V : ZFCModel.{0}) (L T E : V.obj) :=
  (∃ W, V.Map E V.omega W) ∧ ∀ i, V.mem i V.omega →
    V.sub (V.app L i) T ∧ V.Map (V.app E i) V.omega (V.app L i) ∧
      V.Onto (V.app E i) V.omega (V.app L i)

theorem chartCopy.enumerations (c : chartCopy V L I J U F P A T f π R)
    (u : ∃ x, V.mem x (V.app L V.empty)) :
    ∃ E, chartEnum V (V.app f L) T E := by
  have v := c.placed.hull.c
  have b i (w : V.mem i V.omega) : V.sub (V.app (V.app f L) i) T := by
    rw [c.placed.read w]
    exact v.transitive _ (v.maps.1.2 _ (c.placed.nodes w)).1
  obtain ⟨W,w⟩ := V.map_space V.omega T
  obtain ⟨D,d⟩ := V.relate V.omega W (push (V.app f L) (V.env V.omega))
    (fun s => ∃ X, V.atPair (s 2) (s 0) X ∧ V.Map (s 1) (s 3) X ∧
      ∀ x, V.mem x X → ∃ k, V.atPair (s 1) k x) (by sets16410)
  change V.Rel V.omega W D (fun i e => ∃ X, V.atPair (V.app f L) i X ∧ V.Map e V.omega X ∧
      ∀ x, V.mem x X → ∃ k, V.atPair e k x) at d
  have l := (c.placed.hull.naturals c.placed.stages c.placed.values c.placed.tree.levels).1
  obtain ⟨E,m,y⟩ := select d (by
    intro i z
    obtain ⟨e,h,o⟩ := V.onto_of_small (c.elementary z).1 (c.nonempty u z)
    refine ⟨e,(w _).mpr ⟨h.1,fun _ a => ⟨b _ z _ (h.2 _ a).1,(h.2 _ a).2⟩⟩,
      _,(l.2 _ z).2,h,?_⟩
    intro x r
    obtain ⟨k,t,rfl⟩ := o _ r
    exact ⟨_,(h.2 _ t).2⟩)
  refine ⟨E,⟨_,m⟩,?_⟩
  intro i z
  obtain ⟨X,r,h,t⟩ := y i z
  rw [← map_at l r] at h t
  refine ⟨b _ z,h,?_⟩
  intro x r₁
  obtain ⟨k,g⟩ := t x r₁
  exact ⟨_,(pair_domain h g).1,map_at h g⟩

theorem chartEnum.total (u : chartEnum V L T E) (i : V.obj) (z : V.mem i V.omega) :
    ∃ e, V.atPair E i e ∧ V.Map e V.omega (V.app L i) ∧ V.Onto e V.omega (V.app L i) :=
  ⟨_,(u.1.choose_spec.2 _ z).2,(u.2 _ z).2⟩

theorem chartEnum.unique (u : chartEnum V L T E) (i a b : V.obj)
    (x : V.atPair E i a) (y : V.atPair E i b) : a = b :=
  (map_at u.1.choose_spec x).symm.trans (map_at u.1.choose_spec y)

theorem chartEnum.index (u : chartEnum V L T E) (i a : V.obj) (x : V.atPair E i a) :
    V.mem i V.omega := (pair_domain u.1.choose_spec x).1


end IU13B2.Dyadic.InternalTree.Loom
