import B2InsideEnlarge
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


def innerFiber (V : ZFCModel.{0}) : innerCriterion V :=
  fun t _ Q _ _ => ∃ i y, t = V.ordered i y ∧ V.mem y Q

theorem innerFiber.ticket (V : ZFCModel.{0}) : innerTicket V (innerFiber V) := by
  intro i j k l m
  unfold innerFiber
  apply relativeTicket.unpair
  apply relativeTicket.mem

theorem innerFiber.internal (h : innerRule V A (innerFiber V)) (w : V.mem f A) (u : V.mem Q A)
    (m : V.Map f D A) (d : V.sub E D) (p : fixedFiber V D f Q E)
    (t : V.Map i E Q) (e : ∀ k, V.mem k E → V.app i k = V.app f k) :
    V.mem i A := by
  obtain ⟨P,j',l,k⟩ := h _ w _ u _ w _ w
  suffices P = i from this ▸ j'
  apply V.laws.ext
  intro z
  constructor
  · intro b
    have r := l _ b
    obtain ⟨x,y,rfl,q⟩ := (k _ r).mp b
    have v := (p _ (pair_domain m r).1).mpr ⟨_,q,r⟩
    have eq := (e _ v).trans (map_at m r)
    exact eq ▸ (t.2 _ v).2
  intro b
  obtain ⟨x,v,rfl⟩ := t.1 _ b
  have r : V.atPair f x (V.app i x) := by rw [e _ v]; exact (m.2 _ (d _ v)).2
  exact (k _ r).mpr ⟨_,_,rfl,(t.2 _ v).1⟩

structure innerSurround (V : ZFCModel.{0}) (A Q : V.obj) : Prop where
  outer : innerGround V A
  inner : innerGround V Q
  mem : V.mem Q A
  fiber : innerRule V A (innerFiber V)
  closed : fixedClosed V A Q

theorem localMove.surround (a : localMove V δ W H κ ℓ θ R Y j (V.app W η))
    (l : Inaccessible V η) (ed : V.mem η δ) (m : Inaccessible V μ) (d : V.mem μ δ)
    (q : V.mem (V.app W η) (V.app W μ)) :
    ∃ P, V.mem P (V.app W δ) ∧ innerSurround V P a.T := by
  have h := a.issuer
  have v := h.v
  have o := h.h.1.1
  have y := (v.trans o (below_top d))
  obtain ⟨b,z⟩ := a.enlarge q (column_level v d) y
  obtain ⟨H₁,h₁⟩ := v.restrict o d
  have eq := v.agree h₁ o (below_top d) (at_top _ _)
  obtain ⟨H₂,h₂⟩ := v.restrict o ed
  have eq' := v.agree h₂ o (below_top ed) (at_top _ _)
  have ea : Elementary V (V.app H₂ η) a.T a.f := by rw [← eq']; exact a.step
  have eb : Elementary V (V.app H₁ μ) b.T b.f := by rw [← eq]; exact b.step
  have t : innerGround V b.T := innerGround.image m h₁ eb b.after
  have g : innerGround V a.T := innerGround.image l h₂ ea a.after
  have p : innerRule V (V.app W μ) (innerFiber V) := by
    rw [eq]
    apply innerRule.rank h₁
    unfold innerFiber; sets16410
  have c : fixedClosed V (V.app W μ) (V.app W η) := by
    rw [eq']
    exact fixedClosed.rank l h₂ _
  exact ⟨_,b.small,t,g,z.target.symm ▸ (b.step.1.2 _ q).1,
    p.move (innerFiber.ticket V) (innerEmbedding.ofFull b.step y b.after) q,
    z.target.symm ▸ c.image b.step y b.after q⟩

end IU13B2.Dyadic.InternalTree.Loom
