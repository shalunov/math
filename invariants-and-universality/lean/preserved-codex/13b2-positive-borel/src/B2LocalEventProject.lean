import B2LocalEventTrim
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


variable {S₀ : returnData V} {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (q₀ : ownedQuotient V Z X j δ H A η k w T L p S₀)


include q₀ in
theorem ownedQuotient.cutProject (l : V.mem r A) (d : ownedIndex V A S₀ a D)
    (e : ownedIndex V A S₀ b C)
    (v : fixedProjection V (V.app S₀.f r) a b)
    (h : ∀ x, V.mem x D → cutsTo V r C x) :
    ∃ u, V.mem u A ∧ fiberChange V S₀.f a b D C u := by
  have p : requestFormula V (fun _ r C _ _ x y => V.mem y C ∧ fixedProjection V r x y) :=
    ⟨by unfold fixedProjection; int16410,fun _ _ _ _ _ _ =>
      (relativeTicket.mem _ _ _).both (fixedProjection.ticket _ _ _ _)⟩
  obtain ⟨u,m,n,q⟩ := q₀.path.obtainRow q₀.lists q₀.low q₀.domain q₀.level d.dom p
    (q₀.sub _ l) (q₀.sub _ e.dom) q₀.domain q₀.domain (fun _ w => by
      obtain ⟨y,a,b⟩ := h _ w
      exact ⟨_,q₀.path.target _ (q₀.sub _ e.dom) _ a,a,b⟩)
  have t : V.Map u D C := ⟨n.1,fun _ w => ⟨(q _ w).1,(n.2 _ w).2⟩⟩
  have y := q₀.lowRow d.dom d.sub m (fixedMapUp (q₀.bridge.core.source _ e.dom) t)
  have rule : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      ∀ y, V.mem y (s 1) → fixedProjection V (s 2) x y → V.atPair (s 3) x y) := by
    repeat' first | apply fixedProjection.ticket | apply relativeTicket.inside |
      apply relativeTicket.imp | apply relativeTicket.atPair
  have step := q₀.inner.read rule (push D (push C (push r (V.env u)))) (by
    rintro (_|_|_|z); exact d.dom; exact e.dom; exact l; exact y)
  refine ⟨_,y,t,step.mp ?_ _ d.hit _ e.hit v⟩
  change ∀ x, V.mem x D → ∀ y, V.mem y C → fixedProjection V r x y → V.atPair u x y
  intro x a y b z
  rw [← (q _ a).2.unique z q₀.bridge.core.pure (e.sub _ (q _ a).1) (e.sub _ b)]
  exact (n.2 _ a).2

end IU13B2.Dyadic.InternalTree.Loom
