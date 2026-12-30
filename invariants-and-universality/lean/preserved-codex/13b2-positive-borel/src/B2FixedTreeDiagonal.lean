import B2FixedTreeClass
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

/-- The singleton-domain constant, with the empty tuple as index and
    label, lies in the predecessor even when wider seed closure fails. -/
theorem fixedSource.constant (a : localMove V δ W H κ ℓ θ R Y j A)
    (h : chartLists V A) (xa : V.mem x A) :
    ∃ g, fixedSource a (V.ordered g V.empty) ∧
      SeedConstant V (V.succ V.empty) A g x ∧
      V.app a.q (V.ordered g V.empty) = V.app a.f x := by
  have z := V.laws.infinity.1.1
  have s := V.laws.infinity.1.2 _ z
  have w := (V.mem_succ V.empty V.empty).mpr (.inr rfl)
  have em (B : V.obj) : V.Map V.empty V.empty B :=
    ⟨fun _ u => (V.laws.empty_spec _ u).elim,fun _ u => (V.laws.empty_spec _ u).elim⟩
  have si := (a.edge.labels _).mpr (show DistinctFiniteSeed V ℓ V.empty from
    ⟨⟨_,z,LevyGraph.of_map (em _)⟩,fun _ _ _ l => (V.laws.empty_spec _ l).elim⟩)
  have d : V.sub (V.succ V.empty) a.K := by
    intro i t
    have l := ((V.mem_succ _ _).mp t).resolve_left (V.laws.empty_spec _)
    rw [l]
    exact (a.edge.tuples _).mpr ⟨_,z,em _⟩
  obtain ⟨g,m,r⟩ := IU1796.History.constant_graph (V.succ V.empty) xa
  have ga := h.tuple s m
  have e := a.issuer
  have tr := e.r.trans e.θo (at_top _ _)
  have ax := issuer_below e _ e.ax
  have ωx := tr _ ax _ h.omega
  have f := (actual_selected_omega_fixed e.el tr e.ty ωx).2
  have hit := (e.el.mem_iff (tr _ ωx _ z) (tr _ ωx _ s)).mpr w
  rw [f _ z] at hit
  have rep : fixedSource a (V.ordered g V.empty) :=
    ⟨g,V.empty,_,_,ga,si,⟨d,LevyGraph.of_map m⟩,
      (a.edge.table.2 _ ((V.laws.power_spec _ _).mpr d)).2,
      (a.edge.read₁ _ _ d).mpr ⟨si,hit⟩,rfl⟩
  refine ⟨g,rep,⟨LevyGraph.of_map m,?_⟩,?_⟩
  · intro y h'
    rw [← r _ h']
    exact (m.2 _ h').2
  obtain ⟨i,p⟩ := a.raw
  apply p.el.2.1 _ _ (a.edge.map.2 _ rep.sub).1 (a.step.1.2 _ xa).1
  rw [p.eval _ _ rep.sub,p.square _ xa]
  have gm := elementary_literal_map_image e.el tr e.ty (tr _ ωx _ s) ax (tr _ ax _ ga) m
  have v := e.el.atPair tr e.ty (tr _ ax _ ga) (m.2 _ w).2
  rw [f _ z,r _ w] at v
  exact map_at gm v

theorem fixedClass.holds (c : fixedClass a₁ D B q) (h : chartLists V A) :
    V.Map a₁.f A B ∧ V.InjOn a₁.f A ∧
      ∀ x y, V.mem x A → V.mem y A → (V.mem (V.app a₁.f x) (V.app a₁.f y) ↔ V.mem x y) := by
  refine ⟨⟨a₁.step.1.1,?_⟩,a₁.step.2.1,fun _ _ u v => a₁.step.mem_iff u v⟩
  intro x w
  obtain ⟨g,p,_,e⟩ := fixedSource.constant a₁ h w
  have l := (c.points _).mpr p
  exact ⟨(c.agree _ l).trans e ▸ (c.quotient.2 _ l).1,(a₁.step.1.2 _ w).2⟩

end IU13B2.Dyadic.InternalTree.Loom
