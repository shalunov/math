import B2FixedTreeCapacity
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

/-- A family of points in the short target whose full power set
    cannot be there. This involves no second issuer or target equation. -/
theorem localMove.missedPower (a : localMove V δ W H κ ℓ θ R Y j A)
    (base : chartBase V A) (v : levels V μ H') (h : Inaccessible V μ) (km : V.mem κ μ)
    (ml : V.mem μ ℓ) (inc : V.sub (V.app H' μ) A)
    (p : V.Product μ a.I P) :
    V.sub P a.T ∧ ∃ B, V.sub B P ∧ ¬ V.mem B a.T := by
  have ku := tuplesLow v h km (fun x t => (a.edge.tuples _).mp t)
  have k := v.ordinals h.1.1 (at_top _ _) _ km
  obtain ⟨D,d⟩ := V.cartesian κ a.K
  have du := column_product h v k ku d
  have dv := rank_power_mem h v du
  have bound := a.pointBound v h km dv (inc _ dv) p
  have labels := a.labelImage (inc _ k) base (inc _ ku)
  have w := (a.jumps (inc _ k)).2.1
  have ol := ord_mem a.issuer.h.1.1 a.issuer.ellδ
  have s : V.sub P (V.app a.f D) := by
    intro x t
    obtain ⟨i,u,r,b,rfl⟩ := (p _).mp t
    exact fullRectangle.image a.step a.before a.after (inc _ k) (inc _ ku)
      (inc _ du) d (w _ (ol.1 _ ml _ r)) (labels _ b)
  refine ⟨fun _ t => a.after _ (a.step.1.2 _ (inc _ du)).1 _ (s _ t),?_⟩
  by_contra no
  apply targetNoInjection V P
  apply V.trans _ bound
  apply sub_bound
  intro B y
  have bp := (V.laws.power_spec _ _).mp y
  have b : V.mem B a.T := Classical.byContradiction (fun n => no ⟨B,bp,n⟩)
  exact (rankSubsetCell.image a.step a.before a.after (inc _ du) (inc _ dv) b).mpr
    (fun _ t => s _ (bp _ t))

theorem localMove.noWideSeeds (a : localMove V δ W H κ ℓ θ R Y j A)
    (base : chartBase V A) (v : levels V μ H') (h : Inaccessible V μ) (km : V.mem κ μ)
    (ml : V.mem μ ℓ) (inc : V.sub (V.app H' μ) A)
    (w : Inaccessible V κ') (u : levels V κ' W') (wide : V.mem ℓ κ') :
    ¬seedClosed V κ' a.T := by
  obtain ⟨P,p⟩ := V.cartesian μ a.I
  obtain ⟨s,B,b,n⟩ := a.missedPower base v h km ml inc p
  have i := tuplesLow u w wide (K:=a.I) (by
    intro t m
    obtain ⟨r,a₁,g⟩ := ((a.edge.labels _).mp m).1
    exact ⟨r,a₁,g.map⟩)
  have k := u.ordinals w.1.1 (at_top _ _) _ (w.1.1.1 _ wide _ ml)
  obtain ⟨x,z,l⟩ := rank_member_small w u (column_product w u k i p)
  have e := V.trans (sub_bound b) (V.trans l (sub_bound (w.1.1.1 _ z)))
  exact fun c => n (fixedSmallSets (base.lists a.before a.after a.step) c e
    (fun _ r => s _ (b _ r)))

end IU13B2.Dyadic.InternalTree.Loom
