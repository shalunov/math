import B2FixedTreeOnto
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

theorem fixedReps.quotient (c : fixedReps a₁ Q G₁ W₁) :
    ∃ q, V.Map q W₁ (V.app a₁.f Q) ∧ V.Onto q W₁ (V.app a₁.f Q) ∧
      ∀ t, V.mem t W₁ → V.app q t = V.app a₁.q t := by
  obtain ⟨i,r⟩ := a₁.raw
  obtain ⟨q,b,d⟩ := chartRestrict a₁.edge.map c.sub (fun _ u => u)
  refine ⟨q,⟨b.1,?_⟩,?_,d⟩
  · intro t u
    exact ⟨(d t u).symm ▸ c.lands r u,(b.2 _ u).2⟩
  intro t u
  obtain ⟨y,p,e⟩ := c.onto r u
  exact ⟨y,p,by rw [d _ p]; exact e.symm⟩

theorem fixedReps.diagonal (c : fixedReps a₁ Q G₁ W₁)
    (xq : V.mem x Q) :
    ∃ s g, V.mem s a₁.I ∧ SeedConstant V a₁.K Q g x ∧
      V.mem (V.ordered g s) W₁ ∧ V.app a₁.q (V.ordered g s) = V.app a₁.f x := by
  have a := a₁.edge
  obtain ⟨s,g,v,u,t⟩ := a.diagonal _ _ (a₁.step.1.2 _ (a₁.before _ c.part _ xq)).2
  have m : V.Map g a₁.K Q := by
    refine ⟨u.1.map.1,?_⟩
    intro y w
    exact ⟨(map_at u.1.map (u.2 _ w)).symm ▸ xq,(u.1.map.2 _ w).2⟩
  have z := (pair_domain a.map t).1
  obtain ⟨_,_,D,B,_,_,h,p,b,e⟩ := (a.reps _).mp z
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  have l : D = a₁.K := by
    apply V.laws.ext
    intro y
    exact ⟨h.1 y,fun w => (pair_domain h.2.map (u.2 _ w)).1⟩
  subst D
  have j : PartialFunctionOn V a₁.K Q g a₁.K := ⟨fun _ w => w,LevyGraph.of_map m⟩
  exact ⟨s,g,v,⟨j.2,u.2⟩,(c.reps _).mpr
    ⟨_,_,_,_,(c.graphs _).mpr ⟨_,j⟩,v,j,p,b,rfl⟩,map_at a.map t⟩

end IU13B2.Dyadic.InternalTree.Loom
