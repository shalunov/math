import B2InsideFiber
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

theorem fixedSlice.back (s : fixedSlice a₁ a₂) (h : innerSurround V A Q)
    (k : V.mem κ Q) (p : fixedSource a₁ x) (w : V.mem (V.app a₁.q x) a₂.T) :
    ∃ y, fixedSource a₂ y ∧ V.app a₂.q y = V.app a₁.q x := by
  have b := a₁.issuer
  have tx := b.r.trans b.θo (at_top _ _)
  have ax := issuer_below b _ b.ax
  have sub := tx _ ax
  have inA := a₁.before _ s.inside
  have ka := h.inner.stock.stock a₂ h.inner.lists k
  rw [s.alphabet] at ka
  have d := p.sub
  obtain ⟨i,r⟩ := a₁.raw
  obtain ⟨g,t,D,C,ga,ti,v,j₁,j₂,rfl⟩ := p
  rw [s.target] at w
  have inside := (r.el.mem_iff (a₁.edge.map.2 _ d).1 (a₁.step.1.2 _ s.inside).1).mpr w
  rw [r.square _ s.inside,r.eval _ _ d] at inside
  rw [← map_at a₁.edge.table j₁] at j₂
  have z := ((a₁.edge.read₁ _ _ v.1).mp j₂).2
  have m := v.2.map
  have dx := sub _ ((h.outer.fields true).domain ga m)
  have jg := elementary_literal_map_image b.el tx b.ty dx ax (sub _ ga) m
  obtain ⟨E,f,l,fq,p,mf,e⟩ := h.trim ga ka v.1 m
  have ex := sub _ (inA _ ((h.inner.fields true).domain fq mf))
  have hit := ((p.image b.el tx b.ty dx (sub _ ga) (sub _ s.inside) ex) _ z).mpr
    ⟨_,inside,(jg.2 _ z).2⟩
  have en : V.sub E a₂.K := by rw [s.alphabet]; exact fun _ u => v.1 _ (l _ u)
  have valid : fixedSource a₂ (V.ordered f t) :=
    ⟨f,t,_,_,fq,s.labels.symm ▸ ti,⟨en,LevyGraph.of_map mf⟩,
      (a₂.edge.table.2 _ ((V.laws.power_spec _ _).mpr en)).2,
      (a₂.edge.read₁ _ _ en).mpr ⟨s.labels.symm ▸ ti,hit⟩,rfl⟩
  obtain ⟨ya,eq⟩ := s.quotient _ valid.sub
  refine ⟨_,valid,eq.trans (r.el.2.1 _ _ (a₁.edge.map.2 _ ya).1 (a₁.edge.map.2 _ d).1 ?_)⟩
  rw [r.eval _ _ ya,r.eval _ _ d]
  exact elementary_seed_restrict b.el tx b.ty dx ax ex (sub _ ga) (sub _ (inA _ fq)) m
    (fixedMapUp inA mf) l e _ hit

end IU13B2.Dyadic.InternalTree.Loom
