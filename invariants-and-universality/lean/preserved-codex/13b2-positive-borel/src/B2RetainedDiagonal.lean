import B2RigidFailure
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

/-- A genuine retained copy position can be rigid. This construction
    works at every stage reached by a root arrow. Its root and target
    are stated explicitly. It does not change a given game's root. -/
theorem retainedDiagonal (ι : Inclusion V N₀) (orig : OriginalTreeDiagram V L I J F)
    (lm : V.Map L V.omega U) (iw : V.mem i V.omega) (ri : TreeStep V I V.empty i)
    (gr : StageArrow V J V.empty i r) :
    ∃ c, CopyPosition N₀ (ι.j L) (ι.j I) (ι.j J) (ι.j r) (ι.j (V.app L i)) (ι.j i) c ∧
      (∀ x, V.mem x (V.app L i) → N₀.app c (ι.j x) = ι.j x) ∧
      ∀ δ W H κ ℓ θ R Y j, ∀ a : localMove V δ W H κ ℓ θ R Y j (V.app L i),
        V.mem κ (V.app L i) →
          ¬ NominalOldStep ι (V.app L i) a.T a.f (ι.j (V.app L i)) c := by
  obtain ⟨g,gg⟩ := orig.arrow _ _ iw iw (.inl rfl)
  have em := orig.admissible _ _ _ iw iw (.inl rfl) gg
  have rm := orig.admissible _ _ _ V.laws.infinity.1.1 iw ri gr
  have ce := actual_inclusion_elementary ι em
  have id (x) (a : V.mem x (V.app L i)) :
      N₀.app (ι.j g) (ι.j x) = ι.j x := by
    rw [lift_app ι em.1 a,diagonal_arrow_fixed orig iw gg a]
  refine ⟨ι.j g,⟨(rank_nat ι).mpr iw,?_,?_,?_⟩,id,?_⟩
  · rw [← ι.zero]
    exact ri.imp (congrArg ι.j) ((ι.graph _ _ _).mpr)
  · rwa [lift_app ι lm iw]
  · intro h x a b
    rw [← ι.zero,lift_app ι lm V.laws.infinity.1.1] at b
    obtain ⟨y,z,rfl⟩ := (ι.members _ _).mp b
    obtain ⟨u,rfl,t⟩ := a
    rw [← ι.zero,← ι.ordered] at t
    obtain ⟨u,v,e,rfl,hit⟩ := actual_inclusion_graph_entry ι t
    have eq : StageArrow V J V.empty i v := ⟨u,ι.inj _ _ e,hit⟩
    rw [orig.unique _ _ _ _ eq gr,lift_app ι rm.1 z,id _ (rm.1.2 _ z).1]
    exact (ι.graph _ _ _).mpr (rm.1.2 _ z).2
  intro δ W H κ ℓ θ R Y j a y
  apply a.rigid_gate y ce
  intro x v
  have mx : V.mem x (V.app L i) :=
    ((V.mem_succ _ _).mp v).elim (a.before _ y _) (fun q => q.symm ▸ y)
  exact ⟨_,(ι.mem _ _).mpr mx,id _ mx⟩

end IU13B2.Dyadic.InternalTree.Loom
