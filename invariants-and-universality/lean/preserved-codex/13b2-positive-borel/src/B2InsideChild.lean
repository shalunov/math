import B2InsideSlice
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

theorem innerEmbedding.transitive (e : innerEmbedding V X Y j) (a : V.mem A X) (u : V.isTrans A) :
    V.isTrans (V.app j A) := by
  have p : relativeTicket V (fun _ s => V.isTrans (s 0)) := by
    apply relativeTicket.inside
    apply relativeTicket.sub
  exact (e.read p (V.env A) (fun _ => a)).mp u

theorem innerComparison.child (c : innerComparison a₁ D B q T f g₀)
    (s : fixedSlice a₁ a₂) (h : innerSurround V A Q) (k : V.mem κ Q) :
    ∃ L P π F G', innerChild a₂ L P π (V.app g₀ Q) F G' ∧
       ∀ x, V.mem x P → V.app F x = V.app f x := by
  obtain ⟨L,P,π,d⟩ := fixedSource.quotient a₂
  have e := s.intersection h k c.classes d
  have sub : V.sub P B := fun _ v => ((e _).mp v).1
  obtain ⟨F,m,eq⟩ := chartRestrict c.iso.map sub (fun _ v => v)
  obtain ⟨G',r,l⟩ := c.restrict s.inside
  have qx := (c.classes.holds h.outer.lists).1
  have qb := (qx.2 _ s.inside).1
  have hit x (b : V.mem x B) : V.mem (V.app f x) (V.app g₀ Q) ↔ V.mem x P := by
    rw [c.reads _ s.inside,c.iso.mem _ _ b qb,e,s.target]
    exact (and_iff_right b).symm
  have t := c.diag.transitive s.inside a₂.before
  have ka := h.inner.stock.stock a₂ h.inner.lists k
  obtain ⟨i,u⟩ := d.support ka h.inner.gen h.inner.lists k
  refine ⟨L,P,π,F,G',⟨h.inner,k,d,⟨m.1,?_⟩,?_,?_,t,?_,i,u,?_,?_,r,?_⟩,eq⟩
  · intro x v
    exact ⟨by rw [eq _ v]; exact (hit _ (sub _ v)).mpr v,(m.2 _ v).2⟩
  · intro y v
    obtain ⟨x,b,rfl⟩ := c.iso.onto _ (c.iso.target _ (c.diag.map.2 _ s.inside).1 _ v)
    have a := (hit _ b).mp v
    exact ⟨_,a,eq _ a⟩
  · intro x y a b p
    rw [eq _ a,eq _ b] at p
    exact c.iso.inj _ _ (sub _ a) (sub _ b) p
  · intro x y a b
    rw [eq _ a,eq _ b]
    exact c.iso.mem _ _ (sub _ a) (sub _ b)
  · intro x a
    rw [eq _ (i _ a)]
    exact c.fixed _ (s.labels ▸ a)
  · intro x a
    rw [eq _ (u _ a),c.low _ a]
  intro x a
  rw [l _ a,c.reads _ (a₁.before _ s.inside _ a),eq _ ((d.holds h.inner.lists).1.2 _ a).1,
    s.acts _ a]

end IU13B2.Dyadic.InternalTree.Loom
