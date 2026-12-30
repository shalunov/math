import B2FixedTreeGenLabels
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

theorem fixedClass.support (c : fixedClass a₁ D B q) (ka : V.mem a₁.K A)
    (e : fixedGenerators V A V.empty) (l : chartLists V A) (k : V.mem κ A) :
    V.sub a₁.I B ∧ V.sub ℓ B := by
  refine ⟨c.labels ka e k,?_⟩
  have h := a₁.issuer
  have tr := h.r.trans h.θo (at_top _ _)
  have ax := issuer_below h _ h.ax
  have sub := tr _ ax
  obtain ⟨_,_,_,_,Z,z,g,gx,m,u⟩ := e _ ka
  have t : relativeTicket V (fun _ s => ∀ t y, V.atPair (s 0) t y →
      (∃ b, V.atPair t (s 1) b) → V.atPair t (s 1) y) := by
    apply relativeTicket.eachEdge
    apply relativeTicket.imp
    apply relativeTicket.outExists
    apply relativeTicket.atPair
  have w := sub _ l.omega
  have law : ∀ t y, V.atPair (V.app j g) t y →
      (∃ b, V.atPair t (V.app j V.empty) b) → V.atPair t (V.app j V.empty) y :=
    (t.move (s:=push g (V.env V.empty)) h.el tr h.ty 2 ax (by
      intro i _
      cases i
      · exact sub _ gx
      exact tr _ w _ V.laws.infinity.1.1)).mp u
  rw [(actual_selected_omega_fixed h.el tr h.ty w).2 _ V.laws.infinity.1.1] at law
  have m' := elementary_literal_map_image h.el tr h.ty (sub _ ka) (sub _ z) (sub _ gx) m
  obtain ⟨i,r⟩ := a₁.raw
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,o,_⟩ := actual_aligned_chosen h a₁.before a₁.after a₁.step.1 a₁.edge
  intro x hx
  obtain ⟨s,si,_,entry⟩ := oneSeedAt o.seeds.coordinates hx
  obtain ⟨p,b⟩ := fixedSource.total r ka gx (fixedMapUp (a₁.before _ z) m) si
  have d := (c.points _).mpr p
  have y := (c.quotient.2 _ d).1
  rw [c.agree _ d] at y
  have e' := law _ _ (m'.2 _ ((a₁.images ka).1 _ si)).2 ⟨_,entry⟩
  obtain ⟨n,_,v⟩ := ((a₁.edge.labels _).mp si).1
  obtain ⟨hx',eq⟩ := r.support (a₁.before _ k) x hx
  have z' := r.el.2.1 _ _ (c.values _ y) hx'
    (b.trans (((map_at v.map e').symm.trans (map_at v.map entry)).trans eq.symm))
  rwa [z'] at y

end IU13B2.Dyadic.InternalTree.Loom
