import B2FirstBookSelection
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

/-- Projected play with the earlier low-history test, and a separate
    fixed first-rank book for the high history. Every child below is
    taken from the same saved opening, even as the width bound changes. -/
def settledTest (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X ξ τ W A j i K L Q : V.obj) (x y : a.ext.obj) :=
  shiftTest G a d c X ξ x y ∧
  ∀ θ, V.Ordinal θ → V.mem δ θ → ∀ t, a.ext.mem t a.ext.omega →
    ∃ m κ N β μ Y Z I J, a.ext.mem t (a.ext.app I a.ext.empty) ∧
      savedOpening G a d c X τ W A j i K L Q θ m κ N β μ Y Z I J ∧
      ∀ ν, V.mem ν δ → ∃ e m' κ', V.mem ν κ' ∧ V.mem μ κ' ∧ V.mem κ' δ ∧
        initialChild G a d c X ξ τ W A j i K L Q θ x y I J e m' κ'

theorem firstBook.settles (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (s : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (w : shiftTest G a₀ d c X ξ xx yy) :
    settledTest G a₀ d c X ξ τ W A₀ j i K L Q xx yy := by
  refine ⟨w,?_⟩
  intro θ o dt _ e
  obtain ⟨m,κ,N,β,μ,Y,Z,I,J,lt,st⟩ := h.start l s d₀ o dt w.2.1 e
  exact ⟨m,κ,N,β,μ,Y,Z,I,J,lt,st,fun _ => h.children l s d₀ o dt w.2.1 st⟩

def settledSigns (G : SharpEMDecoder V) (a : actualAlphabet V δ) (d c ξ P Q : V.obj) :=
  (∃ γ H A j i τ W A₀ B₀ b B K L Q₀, firstBook G a P ξ γ H A j i τ W A₀ B₀ b B K L Q₀ ∧
    ∀ d₁ d₂, dropped V d₁ → dropped a.ext d₂ →
    testMachines a.ext (fun x y => settledTest G a d c P ξ τ W A₀ j i K L Q₀ y (a.ext.app d₂ x))) ∨
  (∃ γ H A j i τ W A₀ B₀ b B K L Q₀, firstBook G a Q ξ γ H A j i τ W A₀ B₀ b B K L Q₀ ∧
    testMachines a.ext (settledTest G a d c Q ξ τ W A₀ j i K L Q₀))

theorem projectionWitness.settles (w : projectionWitness (levyPresentation V δ) R ξ P Q)
    (u : noTable V R) (l : Woodin V δ) (s : entrySymbol G c) (t : allLiteralTails V)
    (q : cofinalSystems a₀ d) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (p : issuedTree G a₀ d c P ξ) (b₁ : issuedTree G a₀ d c Q ξ) :
    settledSigns G a₀ d c ξ P Q := by
  have e := (w.2 a₀.gen).2
  rcases w.forced_side u.failure a₀ with v|v
  · left
    obtain ⟨γ,H,A,j,i,τ,W,A₀,B₀,b,B,K,L,Q₀,h⟩ := firstBook.make G a₀ t l.1 P ξ
    refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,?_⟩
    intro d₁ d₂ m n
    apply testMachines.fromLead
    intro f g
    obtain ⟨y,r,pr,_⟩ := (v _ _ m n).2 _ g
    exact ⟨y,r,h.settles l s d₀ (shiftTest.fromProjection l s q d₀ p (e _ _).1 pr)⟩
  right
  obtain ⟨γ,H,A,j,i,τ,W,A₀,B₀,b,B,K,L,Q₀,h⟩ := firstBook.make G a₀ t l.1 Q ξ
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,?_⟩
  apply testMachines.fromLead
  intro f g
  obtain ⟨y,r,pr,_⟩ := v.2 _ g
  exact ⟨y,r,h.settles l s d₀ (shiftTest.fromProjection l s q d₀ b₁ (e _ _).2 pr)⟩


end IU13B2.Dyadic.InternalTree.Loom
