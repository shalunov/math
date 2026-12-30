import B2RosterCopyShrink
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


variable {C : V.obj}
variable {s₁ : returnData V}
variable {N₁ N₂ M₁ M₂ M₃ p' : V.obj}
variable (s₂ : s₁.edge X A k w T' i' W' p') (o₁ : s₁.base A k w)
    (d₂ : (s₁.lower β u).edge X A k (lowered V β u w) T i W p)
    (o₂ : (s₁.lower β u).base A k (lowered V β u w))
    (rr₁ : rebase V N₁ N₂ e A) (rr₂ : ∀ z ∈ s₁.values w, carried V N₁ e β u z)
    (h : Inaccessible V η) (v₁ : levels V η H) (a₁' : A = V.app H η)
    (h' : Inaccessible V σ) (v' : levels V σ H') (x₀ : X = V.app H' σ)


include s₂ o₁ d₂ o₂ rr₁ rr₂ h v₁ a₁' h' v' x₀ in
theorem returnData.roster (d : entryPick V T' s₁.I W' p' R)
    (l : chartHull V M₁ M₂ M₃ β) (c : chartOn V β T' π)
    (ta : V.mem T' M₂) (ra : V.mem R M₂)
    (carry : ∀ z, V.mem z M₂ → V.mem z N₂ → carried V N₁ e β u z)
    (ba : V.mem s₁.B M₂) (ax : V.mem A X)
    (ux : V.mem u N₁) (um : V.Map u C N₁) (inc : V.sub (V.app β s₁.B) C)
    (sm : omegaRosterClosed V s₁.B) :
    rosterMatch V X T T' i i' β π u s₁.B := by
  have q := returnData.join s₂ o₁ d₂ o₂ rr₁ rr₂ h v₁ a₁' h' v' x₀
  obtain ⟨j,hj⟩ := q.make
  have z := (s₁.lifts rr₂).2
  have la := (rr₂ s₁.L (by simp [values,lowData])).1
  have qa := (rr₂ s₁.q (by simp [values,lowData])).1
  have bt : V.mem (s₁.lower β u).B T := by rw [d₂.2.image]; exact (d₂.1.arrow.1.2 _ ax).1
  have bt' : V.mem s₁.B T' := by rw [s₂.2.image]; exact (s₂.1.arrow.1.2 _ ax).1
  rw [← z] at s₂ d ba bt' inc sm ⊢
  obtain ⟨g,r,a,b⟩ := q.matching hj d l c ta ra
    (fun _ m₀ z₀ => carry _ m₀ (rr₁.target _ (rr₁.arrow.1.2 _ q.names).1 _ z₀))
    (fun _ m₀ z₀ => carry _ m₀ (rr₁.target _ (rr₁.arrow.1.2 _ q.carrier).1 _ z₀))
    d₂.2 s₂.2 la qa ba bt bt'
  have im := q.near.arrowConstants d₂.1.classes d₂.1.arrow.1
  have im' := q.far.arrowConstants s₂.1.classes s₂.1.arrow.1
  have vi : ∀ z, V.mem z M₂ → V.mem z (V.app e (s₁.lower β u).I) → carried V N₁ e β u z :=
    fun _ m₀ z₀ => carry _ m₀ (rr₁.target _ (rr₁.arrow.1.2 _ q.names).1 _ z₀)
  have xt : chartBase V X := x₀.symm ▸ chartBase.rank h' v'
  refine ⟨(q.far.largeClosed s₂.2 ax im' sm).small
      (xt.lists s₂.1.trans s₂.1.target s₂.1.arrow),
    j,g,q.elementary hj,r,fun _ m₀ => q.constants hj im im' m₀,a,b,
    q.sectionMem hj d l c ta ra vi d₂.2 ba ax im um inc r a ux sm bt',?_⟩
  intro Q qm qt ne p₁ pe act
  have t := l.trans ta q.far.target
  have co := chartCount.subset (l.count ta) (t _ qm)
  have m := q.supported hj d l c ta ra vi d₂.2 ba ax im um inc r a
  have w := m.part r.1 (t _ qm) pe.1 act
  have sa : chartSmall V A := a₁'.symm ▸ chartSmall.regular h.2.1 h.2.2.1 v₁
  have pm := fixedMapUp (q.near.target _ (r.1.2 _ qm).1) pe.1
  exact w.internal rr₁ (q.far.smallBase sm) co qt ne (l.trans ba q.far.base.target) (l.count ba)
    q.near.base.source sa q.carrier ux um d₂.1.arrow v' h' x₀ q.near.target bt pm

end IU13B2.Dyadic.InternalTree.Loom
