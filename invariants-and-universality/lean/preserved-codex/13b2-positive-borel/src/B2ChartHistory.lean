import B2ChartPrescribed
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


/-- A previously chosen record of rows on an original initial segment.
    It is tested solely by the two arrow graphs and the recursion rule. -/
structure chartHistory (V : ZFCModel.{0}) (L L' I J J' π n D : V.obj) : Prop where
  length : V.mem n V.omega
  domain : ∃ B, V.Map D (V.succ n) B
  maps : ∀ i, V.mem i (V.succ n) → V.Map (V.app D i) (V.app L i) (V.app L' i)
  root : V.app D V.empty = π
  steps : ∀ m k i j, V.mem m V.omega → V.mem (V.succ m) (V.succ n) →
    chartPred V I k m → StageArrow V J k (V.succ m) i → StageArrow V J' k (V.succ m) j →
    chartComputation V (V.app L m) i j (V.app D k) (V.app D m) (V.app D (V.succ m))

/-- No alternate earlier history has to be discarded or chosen afresh. -/
theorem chartHistory.agrees (h : chartHistory V (V.app f L) L (V.app f I) (V.app f J) J π n D)
    (c : chartCopy V L I J U F P A T f π R) :
    ∀ k, V.mem k (V.succ n) → V.app D k = V.app R k := by
  obtain ⟨B,b⟩ := h.domain
  obtain ⟨Y,y⟩ := c.run.domain
  obtain ⟨S,s⟩ := V.cut (V.succ n) (push D (V.env R))
    (fun v => ∃ a b, V.atPair (v 1) (v 0) a ∧ V.atPair (v 2) (v 0) b ∧ a ≠ b) (by sets16410)
  change ∀ k, V.mem k S ↔ V.mem k (V.succ n) ∧
    ∃ a b, V.atPair D k a ∧ V.atPair R k b ∧ a ≠ b at s
  have t := ord_mem V.omega_ord (V.laws.infinity.1.2 _ h.length)
  have w : V.sub (V.succ n) V.omega := V.omega_ord.1 _ (V.laws.infinity.1.2 _ h.length)
  intro k v
  by_contra no
  have bad := (s _).mpr ⟨v,_,_,(b.2 _ v).2,(y.2 _ (w _ v)).2,no⟩
  obtain ⟨i,l,r⟩ := V.laws.foundation S (fun z => V.laws.empty_spec _ (z ▸ bad))
  obtain ⟨m,a,d,q,g,u⟩ := (s _).mp l
  have good p (pi : V.mem p i) : V.app D p = V.app R p := by
    have pn := t.1 _ m _ pi
    by_contra z
    exact r _ pi ((s _).mpr ⟨pn,_,_,(b.2 _ pn).2,(y.2 _ (w _ pn)).2,z⟩)
  apply u
  rw [← map_at b q,← map_at y g]
  rcases V.pred _ (w _ m) with rfl|⟨j,jw,rfl⟩
  · exact h.root.trans c.run.start.symm
  obtain ⟨p,i₀,j₀,pr,l₁,r₁⟩ := c.placed.steps j jw
  have z := h.steps _ _ _ _ jw m pr l₁ r₁
  rw [good _ (c.placed.hull.forward c.placed.order c.placed.tree.forward _ _ pr.1),
    good _ ((V.mem_succ j j).mpr (.inr rfl))] at z
  exact z.unique (c.run.next _ _ _ _ jw pr l₁ r₁) (h.maps _ m) (c.run.maps _ (w _ m))


end IU13B2.Dyadic.InternalTree.Loom
