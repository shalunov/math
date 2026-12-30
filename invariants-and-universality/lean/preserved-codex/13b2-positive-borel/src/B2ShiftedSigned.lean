import B2ScheduledBranch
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

/-- The comparison is tested on a projected input pair. The same
    book supplies the legal low history and all the high openings. -/
def shiftTest (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X ξ : V.obj) (x y : a.ext.obj) :=
  readyTape G a d c X ξ x y ∧ ordinalProjection a.ext (a.emb.j ξ) (a.emb.j X) x y ∧
  ∃ γ H A j i τ W A₀ B₀ b B K L Q,
    prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b ∧
    descentBook G a X ξ τ W A₀ j B K L Q ∧
    unsafePrefix G a d c X ξ τ W A₀ j K L Q x ∧
    ∀ θ, V.Ordinal θ → V.mem δ θ → ∀ t, a.ext.mem t a.ext.omega →
      ∃ e, a.ext.mem t e ∧ highOpening G a d c X τ W A₀ j i K L Q θ e

theorem shiftTest.fromProjection (l : Woodin V δ) (s : entrySymbol G c)
    (q : cofinalSystems a₀ d) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (a : issuedTree G a₀ d c X ξ)
    (tree : levelTree a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy))
    (g : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy) :
    shiftTest G a₀ d c X ξ xx yy := by
  obtain ⟨ready,γ,H,A,j,i,τ,W,A₀,B₀,b,B,K,L,Q,p,h,t⟩ := readyTape.ofProjection l s q d₀ a tree g
  obtain ⟨_,_,r⟩ := sectionLevels.passes.mpr g
  obtain ⟨_,w,_⟩ := r _ a₀.ext.laws.infinity.1.1
  exact ⟨⟨ready,_,_,_,_,_,_,_,_,_,_,_,_,_,_,p,h,t⟩,g,_,_,_,_,_,_,_,_,_,_,_,_,_,_,p,h,
    h.unsafePrefixAt p l s q d₀ g,fun _ o dt _ e => h.highOpeningAt p l s d₀ w e o dt⟩

def signedShifts (G : SharpEMDecoder V) (a : actualAlphabet V δ) (d c ξ P Q : V.obj) :=
  (∀ d₁ d₂, dropped V d₁ → dropped a.ext d₂ →
    testMachines a.ext (fun x y => shiftTest G a d c P ξ y (a.ext.app d₂ x))) ∨
  testMachines a.ext (shiftTest G a d c Q ξ)

theorem projectionWitness.shifts (w : projectionWitness (levyPresentation V δ) R ξ P Q)
    (u : noTable V R) (l : Woodin V δ) (s : entrySymbol G c)
    (q : cofinalSystems a₀ d) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (p : issuedTree G a₀ d c P ξ) (b₁ : issuedTree G a₀ d c Q ξ) :
    signedShifts G a₀ d c ξ P Q := by
  have e := (w.2 a₀.gen).2
  rcases w.forced_side u.failure a₀ with v|v
  · left
    intro d₁ d₂ m n
    apply testMachines.fromLead
    intro f g
    obtain ⟨y,r,t,_⟩ := (v _ _ m n).2 _ g
    exact ⟨y,r,shiftTest.fromProjection l s q d₀ p (e _ _).1 t⟩
  right
  apply testMachines.fromLead
  intro f g
  obtain ⟨y,r,t,_⟩ := v.2 _ g
  exact ⟨y,r,shiftTest.fromProjection l s q d₀ b₁ (e _ _).2 t⟩

end IU13B2.Dyadic.InternalTree.Loom
