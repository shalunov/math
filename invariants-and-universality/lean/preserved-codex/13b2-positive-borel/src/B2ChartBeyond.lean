import B2ChartAgreement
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


/-- With the high opening and V39's separate inputs, the very same
    predecessor/function and current/label computation applies. -/
theorem savedOpening.computation
    (st : savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z II JJ)
    {u : localMove V δ a₀.H Z κ ℓ θ R B f (V.app a₀.H η)}
    {w : localMove V δ a₀.H Z' κ' ℓ' θ' R' Y' σ (V.app a₀.H η)}
    {v : localMove V δ a₀.H Z κ ℓ θ R B f w.T}
    (rp : shiftMount a₀ Q m κ μ Y Z θ (V.app a₀.H η) ℓ R B f F u)
    (t : highCopy u w v r) (full : Inaccessible V η) (ed : V.mem η δ)
    (ke : V.mem κ' η) (lk : V.mem ℓ κ') :
    ∃ l, Elementary V (V.app a₀.H η) (V.app σ (V.app a₀.H η)) l ∧ V.sub l σ ∧
      V.mem (V.app w.f κ') (V.app l κ') ∧ splitCopy u v w.f l r ∧
      chartComputation V u.I u.f v.f w.f l r ∧
      (∀ x, V.mem x (V.app a₀.H μ) → V.app w.f x = V.app l x) ∧
      (∀ x, V.mem x (V.succ μ) → V.app w.f x = V.app l x) := by
  obtain ⟨_,_,_,l,el,sl,diff,cp,a,b,lab⟩ := st.agreement rp t full ed ke lk
  have h := w.issuer
  obtain ⟨D,y⟩ := h.v.restrict h.h.1.1 h.kδ
  have lo := (u.lowTables y w.issue.inaccessible lk).2.1
  rw [← h.v.agree y h.h.1.1 (below_top h.kδ) (at_top _ _)] at lo
  have sub := u.before _ (h.v.mono h.h.1.1 (below_top ed) ke _ lo)
  have z := (ord_mem h.h.1.1 h.kδ).1 _ lk _ u.issuer.kell
  obtain ⟨D',g⟩ := h.v.restrict h.h.1.1 ed
  have cl : seedClosed V κ (V.app a₀.H η) := by
    rw [h.v.agree g h.h.1.1 (below_top ed) (at_top _ _)]
    exact seedClosed.rank full g (full.1.1.1 _ ke _ z)
  have r₁ := (u.issue.literalSpan u.before u.after u.step.1 cl).2.2.1
  exact ⟨l,el,sl,diff,cp,chartComputation.of_square w.step.1 el.1 u.step.1 v.step.1
    u.after v.after cp.elementary r₁ sub (fun _ k => (lab _ k).2.2) cp.square,a,b⟩


end IU13B2.Dyadic.InternalTree.Loom
