import B2PolicyMovesEnlarged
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


variable {g₀ M₀ : V.obj} {r₀' : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H η)}
/-- The map i and the interpretation of every recorded pair are fixed
    before a later width is given. -/
def rootedAction (r : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H η))
    (X T i : V.obj) :=
  ∃ I K A B E F L q,
    subtreeCarrier V X T i κ ℓ I K A B E F L q ∧
    r.I = I ∧ r.K = K ∧ r.E₁ = E ∧ r.E₂ = F ∧
    returnCut V (V.app a₀.H η) κ ℓ i I K E F L q r.T r.f r.W₀ r.q

theorem returnFrame.action (r : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₀ g₀ r₀')
    (l : Woodin V δ) (z : Inaccessible V ℓ) (u : ampleCarrier V δ a₀.H X)
    (s : stageTower V X) (sq : V.sub Q (V.app a₀.H δ))
    (qx : V.mem Q X) (mx : V.mem m (V.app a₀.H η)) :
    ∃ T i, rootedAction r₀' X T i ∧ cutStep V X X T i ℓ (fun _ => True) ∧
      ¬V.atPair Q m (V.ordered μ Y) ∧ V.atPair (V.app i Q) (V.app i m) (V.ordered μ Y) := by
  have o := l.1.1.1
  have ed := r₀'.issuer.ellδ
  obtain ⟨χ,lc,cd,cs,_⟩ := a₀.highCover l ed
  obtain ⟨σ,cc,sd,big,_⟩ := a₀.highCover l cd
  have es := big.1.1.1 _ cc _ (cs.1.1.1 _ lc _ r.beyond)
  have v := a₀.levelsOk
  have x : V.mem (V.app a₀.H η) (V.app a₀.H σ) :=
    (v.2 _ (below_top sd) _).mpr ⟨_,es,fun _ h => h⟩
  obtain ⟨t,d⟩ := r₀'.enlarge x (column_level v sd) (v.trans o (below_top sd))
  obtain ⟨T,i,L,q,c,y,g⟩ := t.largeStep big sd (big.1.1.1 _ cc _ lc) z u s
  obtain ⟨H₁,v₁⟩ := v.restrict o sd
  obtain ⟨H₂,v₂⟩ := v.restrict o r.small
  have a := d.issuedCut big v₁ (v.agree v₁ o (below_top sd) (at_top _ _))
    r.large v₂ (v.agree v₂ o (below_top r.small) (at_top _ _))
    (stageLevel.root r.large v₂ (ord_mem o r₀'.issuer.kδ)
      ((v.agree v₂ o (below_top r.small) (at_top _ _)) ▸ r.mounted.source))
  have mc := v.mono o (below_top cd) (cs.1.1.1 _ lc _ r.beyond) _ mx
  obtain ⟨_,b,_,k,_,hit⟩ := (r.mounted.expand d).shortLegality big sd cc
    (cs.1.1.1 _ lc _ t.issuer.kell) z sq mc
  exact ⟨_,_,⟨_,_,_,_,_,_,_,_,c,d.labels,d.alphabet,d.unary,d.binary,y.through a x⟩,
    g,r.mounted.absent,y.fullReply c (u.contains _ (column_level v sd))
      (t.before _ x _ mx) qx b k hit⟩

end IU13B2.Dyadic.InternalTree.Loom
