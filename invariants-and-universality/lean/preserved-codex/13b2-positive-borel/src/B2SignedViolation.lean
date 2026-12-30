import B2TapeSupply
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

def testMachines (V : ZFCModel.{0}) (test : V.obj → V.obj → Prop) :=
  ∀ X z D₀ D₁ B, playMachine V X z D₀ D₁ →
    ∃ x y u, V.mem x (C V) ∧ V.mem y (C V) ∧ gamePath V X z D₀ D₁ y u ∧
      playRead V false u B x ∧ test x y

theorem testMachines.fromLead {test : V.obj → V.obj → Prop}
    (h : ∀ f, LeadCausal V f → ∃ y, V.mem y (C V) ∧ test (V.app f y) y) :
    testMachines V test := by
  intro X z D₀ D₁ B m
  obtain ⟨f,u,g⟩ := m.strategy false B
  obtain ⟨y,e,t⟩ := h f u
  obtain ⟨w,p,r⟩ := g y e
  exact ⟨_,y,w,(u.1.2 _ e).1,e,p,r,t⟩

def signedViolation (G : SharpEMDecoder V) (a : actualAlphabet V δ) (d c ξ P Q : V.obj) :=
  (∀ d₁ d₂, dropped V d₁ → dropped a.ext d₂ →
    testMachines a.ext (fun x y => readyTape G a d c P ξ y (a.ext.app d₂ x))) ∨
  testMachines a.ext (readyTape G a d c Q ξ)

theorem projectionWitness.violations (w : projectionWitness (levyPresentation V δ) R ξ P Q)
    (u : noTable V R) (l : Woodin V δ) (s : entrySymbol G c)
    (q : cofinalSystems a₀ d) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (p : issuedTree G a₀ d c P ξ) (b₁ : issuedTree G a₀ d c Q ξ) :
    signedViolation G a₀ d c ξ P Q := by
  have e := (w.2 a₀.gen).2
  rcases w.forced_side u.failure a₀ with v|v
  · left
    intro d₁ d₂ m n
    apply testMachines.fromLead
    intro f g
    obtain ⟨y,r,t,_⟩ := (v _ _ m n).2 _ g
    exact ⟨y,r,readyTape.ofProjection l s q d₀ p (e _ _).1 t⟩
  right
  apply testMachines.fromLead
  intro f g
  obtain ⟨y,r,t,_⟩ := v.2 _ g
  exact ⟨y,r,readyTape.ofProjection l s q d₀ b₁ (e _ _).2 t⟩


end IU13B2.Dyadic.InternalTree.Loom
