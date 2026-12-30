import B2ReturnTwin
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


variable (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
variable (l : Woodin V δ) (symbol : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (o : V.Ordinal θ) (dt : V.mem δ θ)
    (pr : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy)

include h l symbol d₀ o dt pr in
theorem firstBook.exactReturn (e₀ : a₀.ext.mem oo a₀.ext.omega) :
    ∃ m κ N β μ Y Z II JJ, a₀.ext.mem oo (a₀.ext.app II a₀.ext.empty) ∧
      savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z II JJ ∧
      ∀ ν, V.mem ν δ → ∃ e m' κ' χ η ℓ R M g,
      ∃ r : localMove V δ a₀.H Z κ ℓ θ R M g (V.app a₀.H η),
        initialChild G a₀ d c X ξ τ W A₀ j i K L Q θ xx yy II JJ e m' κ' ∧
        V.mem ν κ' ∧ V.mem μ κ' ∧ V.mem κ' χ ∧ Inaccessible V χ ∧ V.mem χ η ∧
        returnFrame a₀ Q m κ μ Y Z θ η ℓ R M g r ∧
        returnTwin V r.T (V.app a₀.H η) μ χ ∧
        ∀ w, V.mem μ w → V.mem w η → returnTwin V r.T (V.app a₀.H η) μ w := by
  obtain ⟨m,κ,N,β,μ,Y,Z,II,JJ,late,st,F,mark⟩ := h.returnStart l symbol d₀ o dt pr e₀
  refine ⟨_,_,_,_,_,_,_,_,_,late,st,?_⟩
  intro ν nd
  obtain ⟨e,m',κ',b,t,kd,ch⟩ := h.children l symbol d₀ o dt pr st nd
  obtain ⟨χ,cs,cd,ws,_⟩ := h.rankAfter l symbol d₀ o dt pr st mark.small kd
  have tm := cs.1.1.1 _ ws _ t
  obtain ⟨η,ℓ,R,M,g,r,ce,p⟩ := h.returnFrameAfter l symbol d₀ o dt pr st mark tm cd
  have f := h.onOriginal l symbol d₀ o dt pr st p
  exact ⟨_,_,_,_,_,_,_,_,_,r,ch,b,t,ws,cs,ce,p,f _ tm ce,f⟩

end IU13B2.Dyadic.InternalTree.Loom
