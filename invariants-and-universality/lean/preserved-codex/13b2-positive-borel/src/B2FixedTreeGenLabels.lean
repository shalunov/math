import B2FixedTreeGenMove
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

theorem fixedClass.labels (c : fixedClass a₁ D B q) (ka : V.mem a₁.K A)
    (e : fixedGenerators V A V.empty) (k : V.mem κ A) : V.sub a₁.I B := by
  have h := a₁.issuer
  have tr := h.r.trans h.θo (at_top _ _)
  have ax := issuer_below h _ h.ax
  have sub := tr _ ax
  obtain ⟨f,fx,m,u,_⟩ := e _ ka
  have t : relativeTicket V (fun _ s => ∀ t, V.mem t (s 0) → V.atPair (s 1) t t) := by
    apply relativeTicket.inside
    apply relativeTicket.atPair
  have law : ∀ t, V.mem t (V.app j a₁.K) → V.atPair (V.app j f) t t :=
    (t.move (s:=push a₁.K (V.env f)) h.el tr h.ty 2 ax (by
      intro i l
      cases i
      · exact sub _ ka
      exact sub _ fx)).mp u
  have m' := elementary_literal_map_image h.el tr h.ty (sub _ ka) (sub _ ka) (sub _ fx) m
  obtain ⟨i,r⟩ := a₁.raw
  intro s si
  obtain ⟨p,b⟩ := fixedSource.total r ka fx (fixedMapUp (a₁.before _ ka) m) si
  have w := (c.points _).mpr p
  have z := (c.quotient.2 _ w).1
  rw [c.agree _ w] at z
  have eq := b.trans (map_at m' (law _ ((a₁.images ka).1 _ si)))
  obtain ⟨n,nw,g⟩ := ((a₁.edge.labels _).mp si).1
  have lo := ord_mem h.h.1.1 h.ellδ
  have y := seed_literal r.el a₁.after (h.el.map_trans h.ty ax a₁.before)
    (a₁.edge.map.2 _ p.sub).1
    (show V.sub n ℓ from fun _ l => lo.1 _ (lo.1 _ h.kell _ h.ωκ) _ (V.omega_ord.1 _ nw _ l))
    (by rw [eq]; exact g.map) (r.support (a₁.before _ k))
  rwa [y,eq] at z

end IU13B2.Dyadic.InternalTree.Loom
