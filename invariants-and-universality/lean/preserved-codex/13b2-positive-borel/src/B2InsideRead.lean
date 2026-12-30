import B2InsideDiagonal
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

theorem innerChild.paired (h : innerChild a₁ D B q T f g₀) (a : V.mem x B) (b : V.mem y B) :
    V.mem (V.pair x y) B ∧ V.app f (V.pair x y) = V.pair (V.app f x) (V.app f y) := by
  have l := h.ground
  have ka := l.stock.stock a₁ l.lists h.critical
  have m := h.classes.pairs ka l.lists l.pairs a b
  refine ⟨m,V.laws.ext _ _ ?_⟩
  intro z
  rw [V.laws.pair_spec]
  constructor
  · intro u
    obtain ⟨z',t,rfl⟩ := h.onto _ (h.target _ (h.map.2 _ m).1 _ u)
    rcases (V.laws.pair_spec _ _ _).mp ((h.mem _ _ t m).mp u) with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  rintro (rfl|rfl)
  · exact (h.mem _ _ a m).mpr ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  exact (h.mem _ _ b m).mpr ((V.laws.pair_spec _ _ _).mpr (.inr rfl))

theorem innerChild.graph (h : innerChild a₁ D B q T f g₀)
    (a : V.mem x A) (l : V.mem z a₁.I) (b : V.mem y B) :
    V.atPair (V.app g₀ x) z (V.app f y) ↔ V.atPair (V.app a₁.f x) z y := by
  have m := (h.classes.holds h.ground.lists).1
  have u := h.labels _ l
  obtain ⟨p,r⟩ := h.paired u u
  obtain ⟨t,s⟩ := h.paired u b
  obtain ⟨o,e⟩ := h.paired p t
  rw [r,s,h.fixed _ l] at e
  have a' := h.mem _ _ o (m.2 _ a).1
  rw [e,← h.reads _ a] at a'
  exact a'

theorem innerChild.factors (h : innerChild a₁ D B q T f g₀)
    (r : rawFactor a₁ i) (a : V.mem x A) (l : V.mem z a₁.I) (b : V.mem y B) :
    V.atPair (V.app g₀ x) z (V.app f y) ↔ V.atPair (V.app j x) z (V.app i y) := by
  have u := h.classes.values _ (h.labels _ l)
  have v := a₁.issuer
  have e := graphAt_iff r.el a₁.after (v.el.map_trans v.ty (issuer_below v _ v.ax) a₁.before)
    (a₁.step.1.2 _ a).1 u (h.classes.values _ b)
  rw [r.square _ a,r.seed h.critical u l] at e
  exact (h.graph a l b).trans e.symm

end IU13B2.Dyadic.InternalTree.Loom
