import B2ChartHistory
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


theorem chartCopy.prefix (c : chartCopy V L I J U F P A T f π R)
    (nw : V.mem n V.omega) :
    ∃ D, chartHistory V (V.app f L) L (V.app f I) (V.app f J) J π n D := by
  have w : V.sub (V.succ n) V.omega := V.omega_ord.1 _ (V.laws.infinity.1.2 _ nw)
  obtain ⟨D,m,t⟩ := chartRestrict c.run.domain.choose_spec w (fun _ p => p)
  have z : V.mem V.empty (V.succ n) := by
    rcases V.omega_ord.2.2 _ _ V.laws.infinity.1.1 nw with e|e|e
    · exact (V.mem_succ _ _).mpr (.inr e)
    · exact (V.mem_succ _ _).mpr (.inl e)
    exact (V.laws.empty_spec _ e).elim
  refine ⟨D,nw,⟨_,m⟩,?_,(t _ z).trans c.run.start,?_⟩
  · intro i u
    rw [t _ u]
    exact c.run.maps _ (w _ u)
  intro m' k i j mw l p a b
  have sub := (ord_mem V.omega_ord (V.laws.infinity.1.2 _ nw)).1 _ l
  rw [t _ (sub _ (c.placed.hull.forward c.placed.order c.placed.tree.forward _ _ p.1)),
    t _ (sub _ ((V.mem_succ _ _).mpr (.inr rfl))),t _ l]
  exact c.run.next _ _ _ _ mw p a b

theorem chartHistory.extend (h : chartHistory V (V.app f L) L (V.app f I) (V.app f J) J π n D)
    (c : chartCopy V L I J U F P A T f π R)
    (p : chartPred V (V.app f I) k n)
    (a : StageArrow V (V.app f J) k (V.succ n) i) (b : StageArrow V J k (V.succ n) j) :
    ∃ τ, Elementary V (V.app (V.app f L) (V.succ n)) (V.app L (V.succ n)) τ ∧
      chartComputation V (V.app (V.app f L) n) i j (V.app D k) (V.app D n) τ ∧
      chartHistory V (V.app f L) L (V.app f I) (V.app f J) J π (V.succ n)
        (V.adjoin D (V.ordered (V.succ n) τ)) := by
  have w := V.laws.infinity.1.2 _ h.length
  have l := (V.mem_succ (V.succ n) (V.succ n)).mpr (.inr rfl)
  have z := h.agrees c
  have e := c.run.next _ _ _ _ h.length p a b
  rw [← z _ (c.placed.hull.forward c.placed.order c.placed.tree.forward _ _ p.1),
    ← z _ ((V.mem_succ n n).mpr (.inr rfl))] at e
  refine ⟨_,(c.elementary w).2,e,?_⟩
  obtain ⟨G,u⟩ := c.prefix w
  have m := u.domain.choose_spec
  have d := h.domain.choose_spec
  have eq : G = V.adjoin D (V.ordered (V.succ n) (V.app R (V.succ n))) := by
    apply V.laws.ext
    intro x
    rw [V.adjoin_iff]
    constructor
    · intro t
      obtain ⟨y,v,rfl⟩ := m.1 _ t
      rw [u.agrees c _ v]
      rcases (V.mem_succ _ _).mp v with r|rfl
      · rw [← z _ r]
        exact .inl (d.2 _ r).2
      exact .inr rfl
    rintro (t|rfl)
    · obtain ⟨y,v,rfl⟩ := d.1 _ t
      have r := (V.mem_succ _ _).mpr (.inl v)
      rw [z _ v,← u.agrees c _ r]
      exact (m.2 _ r).2
    rw [← u.agrees c _ l]
    exact (m.2 _ l).2
  exact eq ▸ u


end IU13B2.Dyadic.InternalTree.Loom
