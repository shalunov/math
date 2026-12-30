import B2IssuerSinglePoint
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

/-- In addition to a genuine high opening and child on consecutive
    carriers, exhibit the exact obstruction for every second issuer at
    the specified width on that carrier. -/
def missedChild (G : SharpEMDecoder V) (a : actualAlphabet V δ)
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
      ∃ p D χ, nextIssuerCut r.issue p D χ ∧ κ' ≠ χ ∧ ¬ meetsNext r.issue s.issue ∧
        ∀ X' q (z : issuedEdge V r.T X' q), V.isTrans X' → V.Map q r.T X' →
          z.κ = κ' → ¬ meetsNext r.issue z

variable {g' R' M' : V.obj}

theorem firstBook.miss_on
    (ch : initialChild G a₀ d c X ξ τ W A₀ j i K L Q θ xx yy II JJ ee n ν)
    (r : localMove V δ a₀.H Z κ ℓ θ R' M' g' (V.app a₀.H η))
    (mount : shiftMount a₀ Q m κ μ Y Z θ (V.app a₀.H η) ℓ R' M' g' F r)
    (large : Inaccessible V η) (ed : V.mem η δ) (fx : V.mem F (V.app a₀.H η))
    (ke : V.mem ν η) (cl : seedClosed V κ (V.app a₀.H η)) (lk : V.mem ℓ ν)
    (cut : nextIssuerCut r.issue p D χ) (ne : ν ≠ χ) :
    missedChild G a₀ d c X ξ τ W A₀ j i K L Q θ m κ μ Y Z xx yy II JJ ee n ν := by
  have ord := ord_mem large.1.1 ke
  have adj := a₀.levelsOk.ordinals r.issuer.h.1.1 (below_top ed)
  have kT := (issuerTargetOrdinal r.step r.before r.after ord (adj _ ke)).1
  have block (X' q) (z : issuedEdge V r.T X' q) (tx : V.isTrans X')
      (qm : V.Map q r.T X') (eq : z.κ = ν) (ok : meetsNext r.issue z) : False := by
    have sub : V.sub r.issue.ℓ z.κ := by rw [eq]; exact ord.1 _ lk
    exact ne (eq.symm.trans ((cut.test _ _ z tx qm sub (eq.symm ▸ kT)).2 ok))
  refine ⟨ch,?_⟩
  obtain ⟨_,_,_,u,v,f,N',β',μ',Y',Z',w,at₁,sl,clear⟩ := ch
  obtain ⟨F',ℓ',R₂,M₂,g₂,_,_,_,second⟩ := sl.2.2.2.2.2.2.2.mount
  obtain ⟨s,sp⟩ := second _ r.small r.after kT
  exact ⟨u,v,f,N',β',μ',Y',Z',w,at₁,sl,clear,η,F,ℓ,R',M',g',F',ℓ',R₂,M₂,g₂,r,s,
    large,ed,fx,ke,cl,lk,mount,sp,p,D,χ,cut,ne,block _ _ s.issue s.after s.step.1 rfl,block⟩


end IU13B2.Dyadic.InternalTree.Loom
