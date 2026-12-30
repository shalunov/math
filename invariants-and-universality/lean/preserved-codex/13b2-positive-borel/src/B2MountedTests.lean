import B2FixedPairSchedule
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

/-- On the tested pair, keep the entire high history. For every actual
    such opening some arbitrarily late offers fail the fixed issuer test,
    even though the two short carriers compose. -/
def mountedTest (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X ξ τ W A j i K L Q : V.obj) (x y : a.ext.obj) :=
  settledTest G a d c X ξ τ W A j i K L Q x y ∧
  ∀ θ, V.Ordinal θ → V.mem δ θ → ∀ m κ N β μ Y Z I J,
    savedOpening G a d c X τ W A j i K L Q θ m κ N β μ Y Z I J →
    ∀ ν, V.mem ν δ → ∃ e m' κ', V.mem ν κ' ∧ V.mem μ κ' ∧ V.mem κ' δ ∧
      mountedChild G a d c X ξ τ W A j i K L Q θ m κ μ Y Z x y I J e m' κ' ∧
      missedChild G a d c X ξ τ W A j i K L Q θ m κ μ Y Z x y I J e m' κ'

theorem firstBook.mounted (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (s : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (w : settledTest G a₀ d c X ξ τ W A₀ j i K L Q xx yy) :
    mountedTest G a₀ d c X ξ τ W A₀ j i K L Q xx yy := by
  refine ⟨w,?_⟩
  intro θ o dt m κ N β μ Y Z I J st ν nd
  obtain ⟨e,m',κ',up,lt,k,t⟩ := h.missed l s d₀ o dt w.1.2.1 st nd
  exact ⟨e,m',κ',up,lt,k,t.mount,t⟩

theorem testMachines.restrictWitness {p q : V.obj → V.obj → Prop}
    (h : testMachines V p) (incl : ∀ x y, p x y → q x y) : testMachines V q := by
  intro X z D₀ D₁ B machine
  obtain ⟨x,y,u,xc,yc,path,read,t⟩ := h X z D₀ D₁ B machine
  exact ⟨x,y,u,xc,yc,path,read,incl x y t⟩

def fixedRootSigns (G : SharpEMDecoder V) (a : actualAlphabet V δ) (d c ξ P Q : V.obj) :=
  (∃ γ H A j i τ W A₀ B₀ b B K L Q₀, firstBook G a P ξ γ H A j i τ W A₀ B₀ b B K L Q₀ ∧
    ∀ d₁ d₂, dropped V d₁ → dropped a.ext d₂ →
    testMachines a.ext (fun x y => mountedTest G a d c P ξ τ W A₀ j i K L Q₀ y (a.ext.app d₂ x))) ∨
  (∃ γ H A j i τ W A₀ B₀ b B K L Q₀, firstBook G a Q ξ γ H A j i τ W A₀ B₀ b B K L Q₀ ∧
    testMachines a.ext (mountedTest G a d c Q ξ τ W A₀ j i K L Q₀))


theorem settledSigns.mounted (h : settledSigns G a₀ d c ξ P Q)
    (l : Woodin V δ) (s : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d) :
    fixedRootSigns G a₀ d c ξ P Q := by
  rcases h with ⟨γ,H,A,j,i,τ,W,A₀,B₀,b,B,K,L,Q₀,t,m⟩|⟨γ,H,A,j,i,τ,W,A₀,B₀,b,B,K,L,Q₀,t,m⟩
  · refine .inl ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,t,?_⟩
    intro d₁ d₂ v w
    exact (m _ _ v w).restrictWitness (fun _ _ => t.mounted l s d₀)
  exact .inr ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,t,m.restrictWitness (fun _ _ => t.mounted l s d₀)⟩


end IU13B2.Dyadic.InternalTree.Loom
