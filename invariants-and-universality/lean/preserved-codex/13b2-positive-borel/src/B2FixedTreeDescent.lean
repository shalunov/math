import B2FixedTreeOver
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

theorem fixedOver.across {b' J' : V.obj} (d : fixedOver V L I J L' J' U' F')
    (r : chartRoster V L I J f E π R W) (c : chartCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (m : fixedMeasure V (V.app L' V.empty) D Z θ μ)
    (tree : ∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty
      (V.app f I) E (V.app f J) π (V.app L V.empty) x)
    (kw : V.mem k V.omega) (lw : V.mem ℓ V.omega) (kl : V.atPair I k ℓ)
    (a : StageArrow V J' V.empty k b) (a' : StageArrow V J' V.empty ℓ b')
    (h : StageArrow V J' k ℓ j') :
    V.mem (V.app (V.app b' μ) (V.app W ℓ))
      (V.app j' (V.app (V.app b μ) (V.app W k))) := by
  have z := V.laws.infinity.1.1
  have g := c.placed.tree
  obtain ⟨j,t⟩ := g.orig.arrow k ℓ kw lw (.inr kl)
  have u := d.acts _ _ _ _ kw lw (.inr kl) t h
  have e := d.outer.admissible _ _ _ kw lw (.inr kl) h
  have x := d.outer.ranks _ kw
  have y := d.outer.ranks _ lw
  have v := d.outer.cocycle _ _ _ _ _ _ z kw lw (g.root _ kw) (.inr kl) a h a'
  obtain ⟨p,o,_⟩ := d.atNode r c l q m tree kw a
  obtain ⟨p',o',_⟩ := d.atNode r c l q m tree lw a'
  have t' := e.atPair x y o.graph (o.rank.2 _ p).2
  rw [← v _ m.graph,u.2 _ (r.members c l q kw)] at t'
  have w := (pair_domain o'.rank t').1
  exact o'.down _ _ (o'.rank.2 _ p').2 _ _ t'
    ((o'.order _ p' _ w).mpr (r.allArrows c l q kw lw kl t))

def fixedRead (V : ZFCModel.{0}) (J' μ W z k t : V.obj) : Prop :=
  ∃ b g w, StageArrow V J' z k b ∧ V.atPair b μ g ∧ V.atPair W k w ∧ V.atPair g w t

theorem fixedOver.read {J' : V.obj} (d : fixedOver V L I J L' J' U' F')
    (r : chartRoster V L I J f E π R W) (c : chartCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (m : fixedMeasure V (V.app L' V.empty) D Z θ μ)
    (tree : ∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty
      (V.app f I) E (V.app f J) π (V.app L V.empty) x)
    (kw : V.mem k V.omega) (a : StageArrow V J' V.empty k b) (t : V.obj) :
    fixedRead V J' μ W V.empty k t ↔ t = V.app (V.app b μ) (V.app W k) := by
  have u := d.outer.admissible _ _ _ V.laws.infinity.1.1 kw (c.placed.tree.root _ kw) a
  obtain ⟨w,o,_⟩ := d.atNode r c l q m tree kw a
  constructor
  · rintro ⟨j,g,x,v,p,m',r'⟩
    rw [d.outer.unique _ _ _ _ v a] at p
    rw [← map_at u.1 p,← map_at r.1.choose_spec m'] at r'
    exact (map_at o.rank r').symm
  rintro rfl
  exact ⟨_,_,_,a,(u.1.2 _ m.graph).2,(r.1.choose_spec.2 _ kw).2,(o.rank.2 _ w).2⟩

end IU13B2.Dyadic.InternalTree.Loom
