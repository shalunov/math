import B2SectionDropPull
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


theorem clipLaw.seeds (l : clipLaw V Y V.omega)
    (t : V.isTrans Y) (d : V.mem ℓ Y) (o : V.Ordinal ℓ) (w₁ : widthGuard V Y V.omega ℓ)
    (m : V.mem Z₀ Y) (h : stageLevel V Y ℓ Z₀)
    (a : V.mem I Y) (b : ∀ x, V.mem x I ↔ DistinctFiniteSeed V ℓ x) :
    V.sub I Z₀ := by
  have s₁ := h.ordinalSub o t d
  intro u k
  obtain ⟨n,p,g⟩ := ((b _).mp k).1
  have q := g.map
  obtain ⟨v,r,z⟩ := l _ d o w₁ _ m h _ (s₁ _ (o.1 _ w₁.1 _ p)) _ (t _ a _ k) _ d q
  have m₀ : V.Map u n Z₀ := ⟨q.1,fun _ n₀ => ⟨s₁ _ (q.2 _ n₀).1,(q.2 _ n₀).2⟩⟩
  have eq : v = u := V.map_ext z.1 m₀ (fun _ j => map_at z.1 (z.2 _ j _ (m₀.2 _ j).1 (m₀.2 _ j).2))
  rwa [eq] at r

theorem stagePreparation.segmentBelow (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V κ) (v : levels V κ H)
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
  exact (segmentTower.image h v e (r.diagram.ranks _ nw) _ a.1 a.2 (s₃.aboveWidth nw o bw)
    (c.original.2 _ nw).1 _ d.1 d.2.1).2 _ m ord

end IU13B2.Dyadic.InternalTree.Loom
