import B2MarkedBankUniform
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


structure bookAhead (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d X τ W A j i L f β P R c Z U : V.obj) : Prop where
  base : playBase G δ (V.ordered X f) τ W A
  test : nextSymbol G c
  bank : shiftBank a f β L P
  filter : testBank V δ P R c Z U
  saved : ∃ S D T t, playRow V G.C A (V.app W τ) j (plusThree V j) S D T ∧
    enduringTests V δ a.H (V.app W τ) T (V.ordered X f) c R ∧
    V.sub Z (V.app a.H δ) ∧ V.mem t V.omega ∧ ∀ x, V.atPair Z t x ↔ V.mem x R
  grow : ∀ κ, V.mem κ δ → ∃ μ N, V.mem κ μ ∧
    highRow G a d X f τ W A j i L β μ N ∧ V.atPair U μ N

theorem firstBook.planAhead
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (symbol : entrySymbol G c) (sym : nextSymbol G Z₂)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (w : entryBack a₀.emb ξ X xx yy ii ww n u v f) :
    ∃ β P R Z₁ U, bookAhead G a₀ d X τ W A₀ j i L f β P R Z₂ Z₁ U ∧
      ∀ p, V.mem p V.omega → ∀ o, a₀.ext.mem o a₀.ext.omega →
        ∀ ν, V.mem ν δ → ∃ e m κ N Z,
          a₀.ext.mem o e ∧ V.mem ν κ ∧ recordHit a₀ d (V.ordered p (V.ordered n v)) κ N e ∧
          a₀.ext.app a₀.F e = a₀.emb.j m ∧
          markedLetter G a₀ d c X τ W A₀ j K f n u v m κ p N U Z := by
  have base := (h.rows l d₀ w).1
  obtain ⟨β,P,R,Z₁,U,bank,flt,save,grow⟩ := h.markOnce l d₀ sym base w.1 w.2.1
  have us : V.sub U (V.app a₀.H δ) := fun _ q => bank.1 _ ((flt _).mp q).1
  obtain ⟨oj,_,gj,_⟩ := h.arena.large.matching
  have tj := oj.1 _ gj _ h.arena.small
  refine ⟨β,P,R,Z₁,U,⟨base,sym,bank,flt,save,grow⟩,?_⟩
  intro p r o e ν x
  obtain ⟨a,u₁,lt⟩ := lengthRead.visible d₀ e x l.1
  obtain ⟨e,κ,N,Z,y,s,rec₀,ps⟩ := w.prepared l symbol d₀ base oj tj r u₁ us
  obtain ⟨v₀,k₀⟩ := lt _ _ s.1 y s.2.2.2
  have up := h.book.admit (at_top _ _) tj (fun _ => rfl) w.1 w.2.1 s rec₀
  exact ⟨e,_,κ,N,Z,v₀,k₀,s,s.2.1,rfl,up,rec₀,ps⟩

end IU13B2.Dyadic.InternalTree.Loom
