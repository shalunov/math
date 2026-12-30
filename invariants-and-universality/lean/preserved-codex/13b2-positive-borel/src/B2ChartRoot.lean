import B2ChartRecursion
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


theorem chartTree.root (d : chartTree V L I J U F) :
    ∀ n, V.mem n V.omega → TreeStep V I V.empty n := by
  have u : ∀ n, V.mem n V.omega → ∀ k, (V.mem k n ∨ k = n) →
      TreeStep V I V.empty k := by
    refine V.induct (push I (V.env V.empty)) (fun s => ∀ k, (V.mem k (s 0) ∨ k = s 0) →
      TreeStep V (s 1) (s 2) k) (by unfold TreeStep; sets16410) ?_ ?_
    · intro k h
      change V.mem k V.empty ∨ k = V.empty at h
      exact .inl ((h.resolve_left (V.laws.empty_spec _)).symm)
    intro n nw ih k l
    change V.mem k (V.succ n) ∨ k = V.succ n at l
    rcases l with a|rfl
    · exact ih k ((V.mem_succ _ _).mp a)
    obtain ⟨i,p⟩ := d.pred _ nw
    have w : TreeStep V I V.empty i := ih i (p.early d.forward nw).2
    rcases w with e|e
    · exact .inr (e.symm ▸ p.1)
    exact .inr (d.trans _ _ _ e p.1)
  exact fun n nw => u n nw _ (.inr rfl)

theorem chartCopy.nonempty (c : chartCopy V L I J U F P A T f π R)
    (u : ∃ x, V.mem x (V.app L V.empty)) (nw : V.mem n V.omega) :
    ∃ x, V.mem x (V.app (V.app f L) n) := by
  have h := c.placed
  have t := h.tree
  have z := V.laws.infinity.1.1
  obtain ⟨g,q⟩ := t.orig.arrow _ _ z nw (t.root _ nw)
  obtain ⟨x,m⟩ := u
  have r := (t.orig.admissible _ _ _ z nw (t.root _ nw) q).1
  have s := h.nodes nw
  rw [h.read nw]
  have a := (r.2 _ m).1
  by_contra v
  have zero := h.hull.nats _ z
  have eq : V.app f (V.app L n) = V.empty := V.laws.ext _ _ (fun b =>
    ⟨fun w => (v ⟨_,w⟩).elim,fun w => (V.laws.empty_spec b w).elim⟩)
  have j := h.hull.c.injective _ _ s zero (eq.trans (h.hull.c.digit z).symm)
  rw [j] at a
  exact V.laws.empty_spec _ a


end IU13B2.Dyadic.InternalTree.Loom
