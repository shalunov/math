import B2InsideChild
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


variable {g₀ : V.obj} {a₂ : localMove V δ W H κ ℓ θ R Y j Q}

theorem innerChild.quotient (h : innerChild a₁ D B q T f g₀) :
    ∃ p, fixedQuotient a₁ D T g₀ p ∧ ∀ x, V.mem x D → V.app p x = V.app f (V.app a₁.q x) := by
  have c := h.classes
  have v := h.ground.fields
  obtain ⟨p,m,b⟩ := actual_seed_pull_function c.quotient h.map
  have read x (u : V.mem x D) := seed_pull_function_read c.quotient h.map m b u
  refine ⟨p,⟨c.points,fun _ _ u => ((c.points _).mp u).domain (v true),h.target,
    m,?_,?_,h.diag.1,h.diag.2.1,fun _ _ w z => h.diag.mem_iff w z,?_⟩,?_⟩
  · intro y w
    obtain ⟨x,u,rfl⟩ := h.onto _ w
    obtain ⟨t,z,rfl⟩ := c.onto _ u
    exact ⟨_,z,read _ z⟩
  · intro x y w z t
    rw [read _ w,read _ z,c.atomic w z t (v t)]
    have u := (c.quotient.2 _ w).1
    have l := (c.quotient.2 _ z).1
    cases t
    · exact (h.mem _ _ u l).symm
    exact ⟨congrArg _,h.inj _ _ u l⟩
  · intro x w
    obtain ⟨t,u,j₁,j₂⟩ := fixedSource.constant a₁ h.ground.lists w
    have y := (c.points _).mpr u
    exact ⟨_,y,j₁,by rw [read _ y,h.reads _ w,c.agree _ y,j₂]⟩
  intro x w
  rw [read _ w,c.agree _ w]

theorem rawFactor.seed (r : rawFactor a₁ i) (k : V.mem κ A) (b : V.mem x a₁.T)
    (l : V.mem x a₁.I) : V.app i x = x := by
  have h := a₁.issuer
  have o := ord_mem h.h.1.1 h.ellδ
  have fix := r.support (a₁.before _ k)
  have w := (fix _ (o.1 _ h.kell _ h.ωκ)).1
  obtain ⟨n,nw,g⟩ := ((a₁.edge.labels _).mp l).1
  obtain ⟨m,d⟩ := seed_transport r.el a₁.after
    (h.el.map_trans h.ty (issuer_below h _ h.ax) a₁.before) b w nw g.map
  have sub : V.sub ℓ (V.app j A) := fun y a => (fix _ a).2 ▸ (r.el.1.2 _ (fix y a).1).1
  exact V.map_ext m (fixedMapUp sub g.map) (fun _ u => (d _ u).trans (fix _ (g.map.2 _ u).1).2)

end IU13B2.Dyadic.InternalTree.Loom
