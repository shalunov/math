import B2ReturnShared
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


/-- Actual comparison on the earlier rank, with a single pair of
    literal, total tables belonging to both carriers. -/
def returnTwin (V : ZFCModel.{0}) (Q A k ℓ : V.obj) :=
  ∃ T i I K Z R E F W q B f L g,
    subtreeCarrier V Q T i k ℓ I K Z R E F W q ∧
    returnCut V A k ℓ i I K E F W q B f L g ∧
    subtreeCarrier V A B f k ℓ I K Z R E F L g ∧
    V.Map E (V.power K) (V.power I) ∧ V.Map F (V.power Z) (V.power R)

theorem returnComparison.twin (r : returnComparison V Q A k ℓ)
    (v : levels V η H) (h : Inaccessible V η) (e : A = V.app H η)
    (t : V.mem A Q) (s : V.mem ℓ η) : returnTwin V Q A k ℓ := by
  subst A
  obtain ⟨T,i,I,K,Z,R,E,F,W,q,B,f,L,g,c,d⟩ := r
  obtain ⟨y,a,b⟩ := c.owns.inRank v h (c.trans _ t) s
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,c,d,⟨y,d.classes,d.source,d.target,d.arrow,d.span,
    d.fixes,d.jump⟩,a,b⟩

variable (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
variable (l : Woodin V δ) (symbol : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (o : V.Ordinal θ) (dt : V.mem δ θ)
    (pr : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy)
    (st : savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z II JJ)

include h l symbol d₀ o dt pr st in
theorem firstBook.onOriginal {M g : V.obj}
    {r : localMove V δ a₀.H Z κ ℓ θ R M g (V.app a₀.H η)}
    (p : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M g r) :
    ∀ w, V.mem μ w → V.mem w η → returnTwin V r.T (V.app a₀.H η) μ w := by
  have k := p.large.1.1.1 _ p.before _ st.2.2.2.2.2.2.1
  have a := h.returnSupports l symbol d₀ o dt pr st r p.mounted p.large p.small k p.reads
  obtain ⟨U,u⟩ := a₀.levelsOk.restrict l.1.1.1 p.small
  have e := a₀.levelsOk.agree u l.1.1.1 (below_top p.small) (at_top _ _)
  intro w mw we
  have wx := (ord_mem l.1.1.1 r.issuer.ellδ).1 _ p.beyond _ we
  have twin := returnSystem.project p (a w ((r.jumps p.mounted.source).2.1 _ wx) mw)
  exact twin.twin u p.large e p.parent we

end IU13B2.Dyadic.InternalTree.Loom
