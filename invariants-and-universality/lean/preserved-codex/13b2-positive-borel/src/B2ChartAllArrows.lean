import B2ChartTables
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


/-- The one enumeration at the root suffices for every stage. Both its
    domain and its range are fixed, and all of its entries are fixed. -/
theorem chartCopy.everyStage (c : chartCopy V L I J U F P A T f π R)
    (base : chartBase V (V.app L V.empty))
    (m : V.Map ρ V.omega T) (u : V.Onto ρ V.omega T)
    (kw : V.mem k V.omega) :
    chartLists V (V.app L k) ∧ V.mem T (V.app L k) ∧ V.mem ρ (V.app L k) := by
  have d := c.placed.tree
  have z := V.laws.infinity.1.1
  obtain ⟨j,v⟩ := d.orig.arrow _ _ z kw (d.root _ kw)
  have e := d.orig.admissible _ _ _ z kw (d.root _ kw) v
  have a := d.orig.ranks _ z
  have b := d.orig.ranks _ kw
  have h := c.placed.hull.c
  obtain ⟨s,t⟩ := base.small.contains h.transitive h.count
  have r := base.small.map (V.refl_bound _) (a _ base.omega) m s
  obtain ⟨i,w⟩ := chartCountableFixed e a b base.omega t r m u h.transitive
  have fix := actual_selected_omega_fixed e a b base.omega
  have q := elementary_literal_map_image e a b base.omega t r m
  rw [i,fix.1] at q
  have eq : V.app j ρ = ρ := by
    refine V.map_ext q m ?_
    intro n nw
    have y := e.atPair a b r (m.2 _ nw).2
    rw [fix.2 _ nw,w _ (m.2 _ nw).1] at y
    exact map_at q y
  exact ⟨base.lists a b e,i ▸ (e.1.2 _ t).1,eq ▸ (e.1.2 _ r).1⟩

theorem chartRoster.members (r : chartRoster V L I J f E π R W)
    (c : chartCopy V L I J U F P A T f π R) (e : chartEnum V (V.app f L) T E)
    (base : chartBase V (V.app L V.empty)) (kw : V.mem k V.omega) :
    V.mem (V.app W k) (V.app L k) := by
  obtain ⟨ρ,m,u⟩ := c.enumerateCollapse
  obtain ⟨h,t,_⟩ := c.everyStage base m u kw
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,x,_,o,_⟩ := r.2 _ kw
  rw [← map_at c.placed.tree.levels x] at o
  exact h.attempt e (h.trans _ t) o

/-- Every prescribed comparison, including padding and non-adjacent
    composites. No countability or closure premise at a later stage. -/
theorem chartRoster.allArrows (r : chartRoster V L I J f E π R W)
    (c : chartCopy V L I J U F P A T f π R) (e : chartEnum V (V.app f L) T E)
    (base : chartBase V (V.app L V.empty))
    (kw : V.mem k V.omega) (lw : V.mem ℓ V.omega)
    (kl : V.atPair I k ℓ) (j₁ : StageArrow V J k ℓ j) :
    ActualAttemptExtends V (V.app W ℓ) (V.app j (V.app W k)) := by
  obtain ⟨ρ,m,u⟩ := c.enumerateCollapse
  obtain ⟨h,t,b⟩ := c.everyStage base m u kw
  exact r.shift c e kw lw kl j₁ h.omega t b m u (r.members c e base kw)


end IU13B2.Dyadic.InternalTree.Loom
