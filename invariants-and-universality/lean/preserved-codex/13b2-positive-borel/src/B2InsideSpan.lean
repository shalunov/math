import B2InsideRead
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

theorem innerChild.span (h : innerChild a₁ D B q T f g₀) : NominalSpan V A T g₀ a₁.I := by
  obtain ⟨i,r⟩ := a₁.raw
  intro y v
  obtain ⟨x,b,rfl⟩ := h.onto _ v
  obtain ⟨u,p,rfl⟩ := h.classes.onto _ b
  obtain ⟨g,s,C,w,l,m,t⟩ := ((h.classes.points _).mp p).evaluate r
  rw [← h.classes.agree _ p] at t
  have z := h.fixed _ l ▸ (h.map.2 _ (h.labels _ l)).1
  refine .inr ⟨g,s,w,l,z,(h.factors r w l b).mpr t,?_⟩
  intro y' u'
  have a := Emb.edge_mem h.target (h.diag.1.2 _ w).1 u'
  obtain ⟨y,d,rfl⟩ := h.onto _ a
  have e := (h.factors r w l d).mp u'
  exact congrArg (V.app f) (r.el.2.1 _ _ (h.classes.values _ d) (h.classes.values _ b)
    ((map_at m e).symm.trans (map_at m t)))

theorem innerChild.line (h : innerChild a₁ D B q T f g₀) :
    V.sub ℓ T ∧ V.sub a₁.I T ∧ NominalSpan V A T g₀ a₁.I ∧
      ∀ s, V.mem s a₁.I → ∃ n, V.mem n V.omega ∧ V.Map s n ℓ := by
  refine ⟨fun x w => h.low _ w ▸ (h.map.2 _ (h.support _ w)).1,
    fun x w => h.fixed _ w ▸ (h.map.2 _ (h.labels _ w)).1,h.span,?_⟩
  intro s w
  obtain ⟨n,z,p⟩ := ((a₁.edge.labels _).mp w).1
  exact ⟨_,z,p.map⟩

end IU13B2.Dyadic.InternalTree.Loom
