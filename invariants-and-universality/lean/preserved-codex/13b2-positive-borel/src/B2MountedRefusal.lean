import B2NoCoveredStep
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

variable {C EL ER ML MR Fl Fr Bdy : V.obj}

variable (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)

variable (l : Woodin V δ) (symbol : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (o : V.Ordinal θ) (dt : V.mem δ θ)


theorem shiftMount.noCoherentChoice
    {κ' ℓ' m' μ' Y' Z' R' M' g' F' R₁ M₁ g₁ : V.obj}
    {r : localMove V δ a₀.H Z κ ℓ θ R₁ M₁ g₁ A}
    {s : localMove V δ a₀.H Z' κ' ℓ' θ R' M' g' r.T}
    (rp : shiftMount a₀ Q m κ μ Y Z θ A ℓ R₁ M₁ g₁ F r)
    (sp : shiftMount a₀ Q m' κ' μ' Y' Z' θ r.T ℓ' R' M' g' F' s)
    (cl : seedClosed V κ A) (lk : V.mem ℓ κ') :
    V.atPair (V.app g₁ Q) (V.app g₁ m) (V.ordered μ Y) ∧
    V.atPair (V.app g' Q) (V.app g' m') (V.ordered μ' Y') ∧
    ∀ p E χ, nextIssuerCut r.issue p E χ →
      ¬ (V.app g' r.T = V.app g₁ A ∧ V.sub p g') :=
  ⟨rp.present,sp.present,fun _ _ _ cut => cut.noPick r.before r.after r.step.1 cl
    s.issue s.after s.step.1 sp.source lk⟩

/-- The original legal high child data with the cut obstruction on
    these very moves and a universal obstruction on all high issuers. -/
def obstructedChild (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X ξ τ W A j i K L Q θ m κ μ Y Z : V.obj) (x y II JJ : a.ext.obj)
    (e : a.ext.obj) (m' κ' : V.obj) :=
  initialChild G a d c X ξ τ W A j i K L Q θ x y II JJ e m' κ' ∧
  ∃ u v f N' β' μ' Y' Z' w,
    entryBack a.emb ξ X x y (a.emb.j (V.succ V.empty)) w (V.succ V.empty) u v f ∧
    settledLetter G a d c X τ W A j i K L Q θ f (V.succ V.empty) V.empty u v m' κ' N' β' μ' Y' Z' e ∧
    (∀ b, ¬rivalOccurrence V ξ j K L f m' (V.succ V.empty) κ' b) ∧
    ∃ η F ℓ R M g F' ℓ' R' M' g',
    ∃ r : localMove V δ a.H Z κ ℓ θ R M g (V.app a.H η),
    ∃ s : localMove V δ a.H Z' κ' ℓ' θ R' M' g' r.T,
      Inaccessible V η ∧ V.mem η δ ∧ V.mem F (V.app a.H η) ∧ V.mem κ' η ∧
      seedClosed V κ (V.app a.H η) ∧ V.mem ℓ κ' ∧
      shiftMount a Q m κ μ Y Z θ (V.app a.H η) ℓ R M g F r ∧
      shiftMount a Q m' κ' μ' Y' Z' θ r.T ℓ' R' M' g' F' s ∧
      (∀ p E χ, nextIssuerCut r.issue p E χ →
        ¬ (V.app g' r.T = V.app g (V.app a.H η) ∧ V.sub p g')) ∧
      ∃ p E χ, nextIssuerCut r.issue p E χ ∧
        ∀ X' q (b' : issuedEdge V r.T X' q), V.isTrans X' → V.Map q r.T X' →
        V.mem b'.κ r.T → V.mem ℓ b'.κ → ¬ (V.app b'.j r.T = V.app g (V.app a.H η) ∧ V.sub p b'.j)

theorem mountedChild.obstructed
    (ch : mountedChild G a₀ d c X ξ τ W A₀ j i K L Q θ m κ μ Y Z xx yy II JJ ee n ν) :
    obstructedChild G a₀ d c X ξ τ W A₀ j i K L Q θ m κ μ Y Z xx yy II JJ ee n ν := by
  obtain ⟨h₀,u,v,f,N',β',μ',Y',Z',w,at₁,sl,clear,η,F,ℓ,R,M,g,F',ℓ',R',M',g',r,s,
    large,ed,fx,ke,cl,lk,rp,sp⟩ := ch
  exact ⟨h₀,u,v,f,N',β',μ',Y',Z',w,at₁,sl,clear,η,F,ℓ,R,M,g,F',ℓ',R',M',g',r,s,
    large,ed,fx,ke,cl,lk,rp,sp,(rp.noCoherentChoice sp cl lk).2.2,r.cannotPick cl⟩

include h l symbol d₀ o dt in
theorem firstBook.mountObstructed
    (pr : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy)
    (st : savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z II JJ)
    (nd : V.mem ν δ) :
    ∃ e m' κ', V.mem ν κ' ∧ V.mem μ κ' ∧ V.mem κ' δ ∧
      obstructedChild G a₀ d c X ξ τ W A₀ j i K L Q θ m κ μ Y Z xx yy II JJ e m' κ' := by
  obtain ⟨e,m',κ',lo,hi,sm,m₀⟩ := h.mountChild l symbol d₀ o dt pr st nd
  exact ⟨e,m',κ',lo,hi,sm,m₀.obstructed⟩

end IU13B2.Dyadic.InternalTree.Loom
