import B2FoldTruthRun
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


def droppedPair (V : ZFCModel.{0}) (X Q W₀ ℓ β η μ w δ : V.obj) :=
  ∃ d : returnData V, 
  let A := V.app W₀ η
  let Y := V.app W₀ δ
  let k := μ
  ∃ T i W q, d.formed Q A X k w T i W q ∧
    ∃ D R α r U p j, rankedRoster V X d.I d.K d.E d.F D R α r U p ∧
    V.mem D Y ∧ V.mem R Y ∧ V.mem α Y ∧ V.mem r Y ∧
    V.mem U Y ∧ V.mem p Y ∧ V.mem j Y ∧ fiberConstants V X U d.K p j ∧
    subtreeCarrier V X U j k w d.I d.K d.Z d.P d.E d.F D p ∧
    returnCut V A k w j d.I d.K d.E d.F D p d.B d.f d.L d.q ∧
    commonCode V X Q T U w d.B d.L d.q ∧
    ∃ R₀, entryPick V U d.I D p R₀ ∧ droppedDescent V X Q W₀ ℓ β η μ w U j R₀ d

theorem localMove.droppedAt (r : localMove V δ W H κ ℓ θ R Y j (V.app W σ))
    (km : V.mem μ η) (hw : Inaccessible V w) (t : V.mem η ℓ) (b : Inaccessible V β)
    (m : V.mem ℓ β) (u : Inaccessible V σ) (l : V.mem β σ) (z : V.mem σ δ)
    (n₀ : V.mem w β) (run : countedPair V (V.app W σ) r.T W ℓ β η μ w δ) :
    droppedPair V (V.app W σ) r.T W ℓ β η μ w δ := by
  obtain ⟨s,T,i,W',q,form,D,R',α,r₀,U,p,i',c₁,c₂,c₃,c₄,c₅,c₆,c₇,c₈,c₉,ed,ec,code,_,pick,rn⟩ := run
  exact ⟨s,_,_,_,_,form,_,_,_,_,_,_,_,c₁,c₂,c₃,c₄,c₅,c₆,c₇,c₈,c₉,ed,ec,code,_,pick,
    r.droppedDescent t b m u l z s form.2.2.2.1 n₀ km hw ⟨ed,ec⟩ rn⟩

variable (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
variable (l : Woodin V δ) (symbol : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (o : V.Ordinal θ) (dt : V.mem δ θ)
    (pr : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy)

include h l symbol d₀ o dt pr in
theorem firstBook.droppedChartAt (e₀ : a₀.ext.mem oo a₀.ext.omega) (bd : V.mem ρ δ) :
    ∃ m κ N β μ Y Z II JJ η ℓ R M g,
    ∃ r : localMove V δ a₀.H Z κ ℓ θ R M g (V.app a₀.H η),
      a₀.ext.mem oo (a₀.ext.app II a₀.ext.empty) ∧
      savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z II JJ ∧
      V.mem ρ η ∧ returnFrame a₀ Q m κ μ Y Z θ η ℓ R M g r ∧
      exactStrength V δ a₀.H ℓ r.T ∧ belowCriticalClosed V κ r.T ∧
      ∀ ν, V.mem ν δ → ∃ e m' κ' χ σ,
        ∃ t : localMove V δ a₀.H Z κ ℓ θ R M g (V.app a₀.H σ),
        initialChild G a₀ d c X ξ τ W A₀ j i K L Q θ xx yy II JJ e m' κ' ∧
        V.mem ν κ' ∧ V.mem ℓ κ' ∧ V.mem κ' χ ∧ Inaccessible V χ ∧
        V.mem χ σ ∧ Inaccessible V σ ∧ V.mem σ δ ∧ fixedSlice t r ∧
        shiftMount a₀ Q m κ μ Y Z θ (V.app a₀.H σ) ℓ R M g (V.app a₀.H η) t ∧
        exactStrength V δ a₀.H ℓ t.T ∧ belowCriticalClosed V κ t.T ∧
        firstDescent V (V.app a₀.H σ) t.T a₀.H ℓ χ η ∧
        ¬seedClosed V κ' t.T ∧
        codedReturn V t.T (V.app a₀.H η) (V.app a₀.H σ) (V.app a₀.H δ) μ χ ∧
        (∀ w, V.mem μ w → V.mem w χ → factorPair V (V.app a₀.H σ) t.T a₀.H ℓ χ η μ w δ) ∧
        (∀ w, V.mem μ w → V.mem w χ → Inaccessible V w →
          droppedPair V (V.app a₀.H σ) t.T a₀.H ℓ χ η μ w δ) ∧
        droppedPair V (V.app a₀.H σ) t.T a₀.H ℓ χ η μ κ' δ := by
  obtain ⟨m,κ,N,β,μ,Y,Z,II,JJ,η,ℓ,R,M,g,r,late,st,b,p,ex,cl,next⟩ :=
    h.countedChartAt l symbol d₀ o dt pr e₀ bd
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,r,late,st,b,p,ex,cl,?_⟩
  intro ν nd
  obtain ⟨e,m',κ',χ,σ,t,ch,nk,lk,kc,cs,cs',big,sd,fixed,hit,y,cl',first,bad,r₁,r₂,w₁,w₂⟩ := next _ nd
  have z := cs.1.1.1 _ kc _ lk
  exact ⟨_,_,_,_,_,t,ch,nk,lk,kc,cs,cs',big,sd,fixed,hit,y,cl',first,bad,r₁,r₂,
    fun w mw wc lg => t.droppedAt p.before lg p.beyond cs z big cs' sd wc (w₁ w mw wc lg),
    t.droppedAt p.before ch.large p.beyond cs z big cs' sd kc w₂⟩

end IU13B2.Dyadic.InternalTree.Loom
