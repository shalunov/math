import B2CarriedAwake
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


/-- The previously unseen request can itself be in T. The new tree
    witness is in S with the same tag, two bit traces and source prefix.
    This covers the designated occurrence; it does not assert that every
    legal offer at an arbitrary occurrence is of this form. -/
theorem markedLetter.designatedChild
    (letter : markedLetter G a₀ d c X τ W A₀ j K f n u v m κ p N U Z)
    (bank : bookAhead G a₀ d X τ W A₀ j i L f β P R' Z₂ Z₁ U)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (sym : entrySymbol G c)
    (wide : ampleCarrier V δ a₀.H D) (tower : stageTower V D)
    (st : segmentTower V D V.omega)
    (hd : V.mem δ D) (rd : V.mem R' D) (qd : V.mem Q D)
    (xd : V.mem X D) (wd₀ : V.mem ξ D) (kd : V.mem K D) (fd : V.mem f D) (jd : V.mem j D)
    (tree : ∀ a b, V.sub a V.omega → V.sub b V.omega →
      levelTree V ξ (sectionLevels V X a b)) (bd : V.mem ρ δ) :
    ∃ μ Y ℓ T i', V.mem ρ μ ∧ V.mem κ μ ∧ highRow G a₀ d X f τ W A₀ j i L β μ Y ∧
      cutStep V D D T i' ℓ (fun _ => True) ∧
      ¬V.atPair Q m (V.ordered μ Y) ∧ V.atPair (V.app i' Q) (V.app i' m) (V.ordered μ Y) ∧
      V.app i' δ = δ ∧
      ∀ m₂ ν p₂ k₂ n₂ u₂ v₂ N₂ w',
        proposedWord V T (readKit G) c m₂ ν p₂ k₂ n₂ u₂ v₂ N₂ →
        V.sub (V.app i' f) w' → V.atPair (V.app i' K) (V.ordered w' m₂) (V.app i' j) →
        ∃ w S j', V.mem ℓ w ∧ V.mem ν w ∧ V.mem w δ ∧ Inaccessible V w ∧
          cutStep V D T S j' w (fun x => V.mem x ℓ) ∧ V.app j' δ = δ ∧
          V.sub w (V.app j' μ) ∧ V.mem (V.app j' μ) δ ∧
          reachedWord V S (V.app j' X) (V.app j' ξ) (V.app j' K) (V.app j' f)
            (V.app j' j) m₂ k₂ u₂ v₂ := by
  obtain ⟨μ,Y,η,ℓ,θ,R,M,g,r,T,i',vμ,kμ,row,hit,iy,frame,hℓ,act,step,neg,pos,eq⟩ :=
    letter.chooseAction h l bank bd wide tower qd hd
  obtain ⟨policy,kt,om⟩ := act.carriesOffers frame bank h l sym wide tower hℓ hd kd fd jd rd
  have tr : V.isTrans T := by
    obtain ⟨_,_,_,_,_,_,_,_,arr,_⟩ := act
    exact arr.target
  refine ⟨μ,Y,ℓ,T,i',vμ,kμ,row,step,neg,pos,eq,?_⟩
  intro m₂ ν p₂ k₂ n₂ u₂ v₂ N₂ w' pr ext proof
  obtain ⟨χ,cd,z,_,read,req⟩ := policy.receive tr kt om pr ext proof
  obtain ⟨w,hw,wd,lw,iχ,_⟩ := a₀.highRank l
    (a₀.levelsOk.ordinals l.1.1.1 (at_top _ _) _ cd) r.issuer.ellδ
  have cw := ordinal_in_actual_rank l.1.1.1 a₀.levelsOk (below_top wd) (ord_mem l.1.1.1 cd) iχ
  obtain ⟨S,j',child⟩ := letter.realizeChild bank frame hit act l wide tower hℓ
    h row sym st hd rd iy xd wd₀ kd fd jd tree req read lw wd cw hw
  exact ⟨w,S,j',lw,hw.1.1.1 _ cw _ req.2.1.1,wd,hw,child⟩

end IU13B2.Dyadic.InternalTree.Loom
