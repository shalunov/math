import B2InsideRank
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


theorem innerSat.move {φ : Formula} (e : Elementary V X Y j)
    (a : V.isTrans X) (b : V.isTrans Y) (w : V.mem y X) (u : V.mem x X) :
    innerSat V X φ y x ↔ innerSat V Y φ (V.app j y) (V.app j x) :=
  (innerSat.ticket V φ 0 1).move (s:=push y (V.env x)) e a b 2 w
    (by rintro (_|m) _; exact w; exact u)

def innerHit (V : ZFCModel.{0}) (X B : V.obj) :=
  ∀ φ : Formula, ∀ x, V.mem x B → ∀ y, V.mem y X →
    innerSat V X φ y x → ∃ z, V.mem z B ∧ innerSat V X φ z x

theorem fixedClass.hit (c : fixedClass a₁ D B q) (ka : V.mem a₁.K A)
    (s : ∀ φ, innerSelect V A φ) : innerHit V a₁.T B := by
  intro φ x u y v b
  obtain ⟨p,px,rfl⟩ := c.onto _ u
  rw [c.agree _ px] at b ⊢
  have h := a₁.issuer
  have tx := h.r.trans h.θo (at_top _ _)
  have ax := issuer_below h _ h.ax
  have sub := tx _ ax
  have ay := h.el.map_trans h.ty ax a₁.before
  obtain ⟨i,r⟩ := a₁.raw
  have rep := (c.points _).mp px
  obtain ⟨f,l,C,fa,li,m,t⟩ := rep.evaluate r
  obtain ⟨U,ua,G',g',gm,w⟩ := s φ _ ka _ fa
  have jg := elementary_literal_map_image h.el tx h.ty (sub _ ka) (sub _ ua) (sub _ g') gm
  obtain ⟨j',j₀,eq'⟩ := fixedRestrict h.el tx h.ty ax
  have sl : innerChosen V (V.app j A) φ (V.app j' f) (V.app j' G') :=
    ((innerChosen.ticket V φ 0 1).move (s:=push f (V.env G')) j₀ a₁.before ay 2 ka
      (by rintro (_|d) _; exact fa; exact g')).mp w
  rw [eq' _ fa,eq' _ g'] at sl
  have o := a₁.edge.map.2 _ rep.sub
  obtain ⟨z,zz,good⟩ := sl _ _ (jg.2 _ ((a₁.images ka).1 _ li)).2 _
    (r.el.1.2 _ v).1 ⟨_,t,(innerSat.move r.el a₁.after ay v o.1).mp b⟩
  have eq := (map_at m zz).symm.trans (map_at m t)
  obtain ⟨d,e⟩ := fixedSource.total r ka g' (fixedMapUp (a₁.before _ ua) gm) li
  rw [eq,← e] at good
  have d' := (c.points _).mpr d
  exact ⟨_,c.agree _ d' ▸ (c.quotient.2 _ d').1,
    (innerSat.move r.el a₁.after ay (a₁.edge.map.2 _ d.sub).1 o.1).mpr good⟩

end IU13B2.Dyadic.InternalTree.Loom
