import B2ReturnFrame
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


def returnComparison (V : ZFCModel.{0}) (Q A k ℓ : V.obj) :=
  ∃ T i I K Z R E F W q B f L g, subtreeCarrier V Q T i k ℓ I K Z R E F W q ∧
    returnCut V A k ℓ i I K E F W q B f L g

theorem returnSystem.project {M g : V.obj}
    {r : localMove V δ a₀.H Z κ ℓ θ R M g (V.app a₀.H η)}
    (p : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M g r)
    (s : returnSystem V r.T μ ν) :
    returnComparison V r.T (V.app a₀.H η) μ ν := by
  obtain ⟨T,i,I,K,Z,R,E,F,W,q,c,b⟩ := s
  obtain ⟨L,v⟩ := a₀.levelsOk.restrict r.issuer.h.1.1 p.small
  have u := a₀.levelsOk.agree v r.issuer.h.1.1 (below_top p.small) (at_top _ _)
  have x := p.parent
  have z : V.mem (V.app L η) r.T := by rw [← u]; exact x
  obtain ⟨B,f,P,j,t⟩ := b _ _ p.large v p.before z
  rw [← u] at t
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,c,t⟩

variable (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
variable (l : Woodin V δ) (symbol : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (o : V.Ordinal θ) (dt : V.mem δ θ)
    (pr : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy)
    (st : savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z II JJ)

include h l symbol d₀ o dt pr st in
theorem firstBook.returnArrow {M g : V.obj}
    {r : localMove V δ a₀.H Z κ ℓ θ R M g (V.app a₀.H η)}
    (p : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M g r)
    (s : V.mem μ ν) (y : V.mem ν η) :
    V.mem ν (V.app r.f (V.succ ν)) ∧
    returnComparison V r.T (V.app a₀.H η) μ (V.app r.f (V.succ ν)) := by
  have d := inaccessible_no_last_rank p.large _ y
  have k := (ord_mem p.large.1.1 y).1 _ s _ st.2.2.2.2.2.2.1
  have lift := h.returnTurn l symbol d₀ o dt pr st r p.mounted p.large p.small
    (below_top k) d p.reads
  have z := a₀.levelsOk.ordinals l.1.1.1 (below_top p.small) _ d
  exact ⟨r.step.ordinal_sub_image r.before r.after z (ord_mem p.large.1.1 d) _ (at_top _ _),
    returnSystem.project p lift⟩

end IU13B2.Dyadic.InternalTree.Loom
