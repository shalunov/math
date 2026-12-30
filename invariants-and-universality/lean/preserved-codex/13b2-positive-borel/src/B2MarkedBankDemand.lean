import B2MarkedBankActionAt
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


theorem bookAhead.lower
    (bank : bookAhead G a₀ d X τ W A₀ j i L f β P R' Z₂ Z₁ U)
    (a : Elementary V D T i') (s : V.isTrans D) (t : V.isTrans T)
    (rd : V.mem R' D) (dd : V.mem δ D) (e : V.app i' δ = δ)
    (request : V.atPair (V.app i' R') χ z) : V.mem χ δ := by
  obtain ⟨_,_,_,_,_,mark,_⟩ := bank.saved
  have g : relativeTicket V (fun _ w => ∀ x y, V.atPair (w 0) x y → V.mem x (w 1)) :=
    relativeTicket.eachEdge 0 (relativeTicket.mem V 1 3)
  have i₀ := (innerEmbedding.ofFull a s t).read g (push R' (V.env δ))
    (by rintro (_|_); exact rd; exact dd)
  exact e ▸ i₀.mp (fun _ _ m => ((mark.2 _ _).mp m).2.1) χ z request

/-- After the first cut and before any request, the same answer is
    fixed for all arguments belonging to the shifted bank. -/
theorem markedLetter.answerAny
    (letter : markedLetter G a₀ d c X τ W A₀ j K f n u v m κ p N U Z)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (bank : bookAhead G a₀ d X τ W A₀ j i L f β P R' Z₂ Z₁ U)
    (ν₀ : V.mem ν δ)
    (wide : ampleCarrier V δ a₀.H D) (tower : stageTower V D)
    (seg : segmentTower V D V.omega)
    (qd : V.mem Q D) (hd : V.mem δ D) (rd : V.mem R' D) :
    ∃ μ Y ℓ T i', V.mem ν μ ∧ V.mem κ μ ∧ highRow G a₀ d X f τ W A₀ j i L β μ Y ∧
      cutStep V D D T i' ℓ (fun _ => True) ∧
      ¬V.atPair Q m (V.ordered μ Y) ∧ V.atPair (V.app i' Q) (V.app i' m) (V.ordered μ Y) ∧
      V.app i' δ = δ ∧
      ∀ χ z, V.atPair (V.app i' R') χ z →
        ∃ w B j', V.mem ℓ w ∧ V.mem χ w ∧ Inaccessible V w ∧ V.mem w δ ∧
          cutStep V D T B j' w (fun x => V.mem x ℓ) ∧ V.atPair (V.app j' Y) Z₂ z ∧
          V.app j' δ = δ ∧ V.sub w (V.app j' μ) ∧ V.mem (V.app j' μ) δ := by
  obtain ⟨μ,Y,η,ℓ,θ,R,M,g,r,T,i',vμ,kμ,row,hit,iy,frame,hℓ,act,step,neg,pos,eq⟩ :=
    letter.chooseAction h l bank ν₀ wide tower qd hd
  refine ⟨μ,Y,ℓ,T,i',vμ,kμ,row,step,neg,pos,eq,?_⟩
  intro χ z request
  have cd : V.mem χ δ := by
    obtain ⟨_,_,_,_,_,_,_,_,e,_⟩ := act
    exact bank.lower e.arrow e.trans e.target rd hd eq request
  obtain ⟨w,hw,wd,lw,iχ,_⟩ := a₀.highRank l
    (a₀.levelsOk.ordinals l.1.1.1 (at_top _ _) _ cd) r.issuer.ellδ
  have cw := ordinal_in_actual_rank l.1.1.1 a₀.levelsOk (below_top wd) (ord_mem l.1.1.1 cd) iχ
  obtain ⟨B,j',t,ans,fixed,rise,bound,_⟩ := letter.testedReturn bank frame hit act l wide tower hℓ seg
    hd rd iy request lw (by rwa [eq]) cw (widthGuard.down hw _)
  exact ⟨w,B,j',lw,cw,hw,wd,t,ans,fixed,rise,bound⟩

end IU13B2.Dyadic.InternalTree.Loom
