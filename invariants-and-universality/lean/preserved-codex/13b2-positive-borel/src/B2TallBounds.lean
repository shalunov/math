import B2TallPreparation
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


theorem stagePreparation.marginAtCard (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : uncountableHeight V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (kw : V.mem k V.omega) (nw : V.mem n V.omega)
    (lt : V.atPair I k n) (a : StageArrow V J k n j) :
    rankMargin V (V.app L n) (V.app j (V.app D k)) (V.app D n) (V.app α n) := by
  have c := s₃.collapsed
  have r := c.copy.placed.tree
  have z := V.laws.infinity.1.1
  obtain ⟨j₀,v'⟩ := r.diagram.arrow _ _ z nw (r.root _ nw)
  have e₀ := r.diagram.admissible _ _ _ z nw (r.root _ nw) v'
  rw [x] at e₀
  have e := r.diagram.admissible _ _ _ kw nw (.inr lt) a
  have tx := r.diagram.ranks _ kw
  have ty := r.diagram.ranks _ nw
  have b := c.original.1.2.1 _ kw
  have dn := s₃.full.2 _ nw
  have dk := s₃.full.2 _ kw
  have an := c.original.1.2.1 _ nw
  exact rankMargin.make ty (r.towersAtCard h v x nw) (segmentTower.imageAtCard h v e₀ ty)
    (segmentClosure.imageAtCard h v e₀ ty) (e.1.2 _ b.1).1 (e.map_ordinal ty b.1 b.2)
    ((stageRegular.shift e tx ty b.1).mp (c.original.2 _ kw).1) (e.1.2 _ dk.1).1
    ((stageLevel.image e tx ty b.1 dk.1).mp dk.2.1) an.1 an.2 (c.original.2 _ nw).1
    dn.1 dn.2.1 (s₃.aboveWidth nw o bw) (c.original.1.2.2 _ _ _ kw nw lt a)

theorem stagePreparation.firstRankAtCard (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : uncountableHeight V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (kw : V.mem k V.omega) (nw : V.mem n V.omega)
    (lt : V.atPair I k n) (ar : StageArrow V J k n j)
    (w : V.mem ℓ (V.app α n)) (t : V.Ordinal ℓ)
    (a : V.mem E (V.app L n)) (l : stageLevel V (V.app L n) ℓ E) :
    V.mem E (V.app j (V.app D k)) ∧ stageLevel V (V.app j (V.app D k)) ℓ E := by
  have r := s₃.marginAtCard h v x o bw kw nw lt ar
  obtain ⟨C,d,g,p,_,q⟩ := r.lowerRank _ w t
  have u := s₃.collapsed.copy.placed.tree
  have m := u.diagram.ranks _ nw _ (s₃.collapsed.original.1.2.1 _ nw).1 _ w
  obtain rfl := (u.towersAtCard h v x nw).unique m t a l d g
  exact ⟨r.trans _ r.strict _ p,q⟩

theorem stagePreparation.segmentBelowAtCard (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : uncountableHeight V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (nw : V.mem n V.omega) (m : V.mem w (V.app D n)) (ord : V.Ordinal w) :
    V.mem w (V.app α n) ∧ ∀ C, V.mem C (V.app L n) → stageLevel V (V.app L n) w C →
      V.mem C (V.app D n) ∧ stageLevel V (V.app D n) w C := by
  have c := s₃.collapsed
  have r := c.copy.placed.tree
  have z := V.laws.infinity.1.1
  obtain ⟨j,v'⟩ := r.diagram.arrow _ _ z nw (r.root _ nw)
  have e := r.diagram.admissible _ _ _ z nw (r.root _ nw) v'
  rw [x] at e
  have a := c.original.1.2.1 _ nw
  have d := s₃.full.2 _ nw
  exact (segmentTower.imageAtCard h v e (r.diagram.ranks _ nw) _ a.1 a.2 (s₃.aboveWidth nw o bw)
    (c.original.2 _ nw).1 _ d.1 d.2.1).2 _ m ord

theorem stagePreparation.rootBoundedAtCard
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : uncountableHeight V κ) (v : levels V κ H) (x : V.app L V.empty = V.app H κ)
    (nw : V.mem n V.omega) (b : rootBound V L J β n z) : V.mem z (V.app D n) := by
  obtain ⟨g,Z,a,w,l,u⟩ := b
  have d := s₃.collapsed.copy.placed.tree
  have r := s₃.collapsed.original.1.2.1 _ nw
  obtain ⟨C,_,_,_,b₀,q⟩ := d.towersAtCard h v x nw _ r.1 r.2
  have r₁ := s₃.full.2 _ nw
  have e₁ := b₀ _ r₁.1 r₁.2.1
  have e₂ := q _ ((s₃.collapsed.original.2 _ nw).2 _ a) _ w l
  rw [← e₁] at e₂
  exact r₁.2.2 _ e₂ _ u

theorem stagePreparation.strictImageAtCard (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : uncountableHeight V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (kw : V.mem k V.omega) (nw : V.mem n V.omega)
    (lt : V.atPair I k n) (a : StageArrow V J k n j) :
    strictCarrier V (V.app j (V.app D k)) := by
  have r := s₃.collapsed.copy.placed.tree
  have e := innerEmbedding.ofFull (r.diagram.admissible _ _ _ kw nw (.inr lt) a)
    (r.diagram.ranks _ kw) (r.diagram.ranks _ nw)
  have g := s₃.marginAtCard h v x o bw kw nw lt a
  exact ⟨g.trans,g.closure,(e.read (restrictionRules.bounded V 0) (V.env (V.app D k))
    (fun _ => (s₃.full.2 _ kw).1)).mp (s₃.strictAtAtCard h v x o bw kw).operations⟩

theorem regionEncoder.highAtCard (h : uncountableHeight V κ) (v : levels V κ H) (w' : V.mem V.omega w) :
    regionEncoder V (V.app H κ) w := by
  intro θ m o e r D _ d
  have t := h.inside v o m
  obtain ⟨L,s'⟩ := v.restrict h.1.1 t
  rw [(h.row v).identify t d,v.agree s' h.1.1 (below_top t) (at_top _ _)]
  exact stageEncoder.regular s' (stageRegular.rankAtCard h v m o r) (o.1 _ e _ w')

theorem regionDecoder.highAtCard (h : uncountableHeight V κ) (v : levels V κ H) (w' : V.mem V.omega w) :
    regionDecoder V (V.app H κ) w := by
  intro θ m o e r D _ d
  have t := h.inside v o m
  obtain ⟨L,s'⟩ := v.restrict h.1.1 t
  rw [(h.row v).identify t d,v.agree s' h.1.1 (below_top t) (at_top _ _)]
  exact stageDecoder.regular s' (stageRegular.rankAtCard h v m o r) (o.1 _ e _ w')

theorem stagePreparation.encoderAtCard (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : uncountableHeight V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (bw : V.mem V.omega β) (nw : V.mem n V.omega) :
    stageEncoder V (V.app D n) := by
  have c := s₃.collapsed
  have r := c.copy.placed.tree
  have z := V.laws.infinity.1.1
  obtain ⟨j,v'⟩ := r.diagram.arrow _ _ z nw (r.root _ nw)
  have e := r.diagram.admissible _ _ _ z nw (r.root _ nw) v'
  have u : regionEncoder V (V.app L V.empty) β := by
    rw [x]
    exact regionEncoder.highAtCard h v bw
  have a := (regionEncoder.shift e (r.diagram.ranks _ z) (r.diagram.ranks _ nw) c.rootHeight.1).mp u
  have d := c.original.1.2.1 _ nw
  have b := c.original.2 _ nw
  have k := s₃.full.2 _ nw
  exact a _ d.1 d.2 (b.2 _ v') b.1 _ k.1 k.2.1

theorem stagePreparation.decoderAtCard (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : uncountableHeight V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (bw : V.mem V.omega β) (nw : V.mem n V.omega) :
    stageDecoder V (V.app D n) := by
  have c := s₃.collapsed
  have r := c.copy.placed.tree
  have z := V.laws.infinity.1.1
  obtain ⟨j,v'⟩ := r.diagram.arrow _ _ z nw (r.root _ nw)
  have e := r.diagram.admissible _ _ _ z nw (r.root _ nw) v'
  have u : regionDecoder V (V.app L V.empty) β := by
    rw [x]
    exact regionDecoder.highAtCard h v bw
  have a := (regionDecoder.shift e (r.diagram.ranks _ z) (r.diagram.ranks _ nw) c.rootHeight.1).mp u
  have d := c.original.1.2.1 _ nw
  have b := c.original.2 _ nw
  have k := s₃.full.2 _ nw
  exact a _ d.1 d.2 (b.2 _ v') b.1 _ k.1 k.2.1

end IU13B2.Dyadic.InternalTree.Loom
