import B2PolicyMovesRespond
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


variable {A₁ T₁ E₁ F₁ K₁ P₁ f₁ : V.obj}

theorem cutStep.carry {r : V.obj → Prop}
    (c : cutStep V X Q Y i ℓ r) (p₀ : planIn V X P T E z G₁ K F A f) :
    planIn V Y (V.app i P) (V.app i T) (V.app i E) (V.app i z)
      (V.app i G₁) (V.app i K) (V.app i F) (V.app i A) (V.app i f) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,_⟩ := c
  exact p₀.image a.arrow a.trans a.target

/-- Input at the original position is just a marked letter. The first
    action and shifted legality hold uniformly before the next width. -/
theorem markedLetter.program
    (letter : markedLetter G a₀ d c X τ W A₀ j K f n u v m κ p N U Z)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (bank : markedBank G a₀ d X τ W A₀ j i L f β P U)
    (x : V.mem ν δ) (o : V.Ordinal θ) (dt : V.mem δ θ)
    (ht : axisHeights V δ ξ Ω W₁ K₀ Y' θ')
    (root : ampleCarrier V δ a₀.H (V.app W₁ Ω))
    (plan : planIn V (V.app W₁ Ω) P₁ T₁ E₁ z G₁ K₁ F₁ A₁ f₁) :
    ∃ μ Y η ℓ R M g, ∃ r : localMove V δ a₀.H Z κ ℓ θ R M g (V.app a₀.H η),
      ∃ T i', V.mem ν μ ∧ V.mem κ μ ∧ highRow G a₀ d X f τ W A₀ j i L β μ Y ∧
      returnFrame a₀ Q m κ μ Y Z θ η ℓ R M g r ∧
      rootedAction r (V.app W₁ Ω) T i' ∧ cutStep V (V.app W₁ Ω) (V.app W₁ Ω) T i' ℓ (fun _ => True) ∧
      ¬V.atPair Q m (V.ordered μ Y) ∧ V.atPair (V.app i' Q) (V.app i' m) (V.ordered μ Y) ∧
      V.app i' δ = δ ∧
      planIn V T (V.app i' P₁) (V.app i' T₁) (V.app i' E₁) (V.app i' z)
        (V.app i' G₁) (V.app i' K₁) (V.app i' F₁) (V.app i' A₁) (V.app i' f₁) ∧
      ∀ w, V.mem ℓ w → V.mem w (V.app i' δ) → widthGuard V T V.omega w →
        ∃ D : returnData V, ∃ B j' L' p', D.edge (V.app W₁ Ω) (V.app a₀.H η) μ w B j' L' p' ∧
          cutStep V (V.app W₁ Ω) T B j' w (fun x => V.mem x ℓ) ∧
          planIn V B (V.app j' P₁) (V.app j' T₁) (V.app j' E₁) (V.app j' z)
            (V.app j' G₁) (V.app j' K₁) (V.app j' F₁) (V.app j' A₁) (V.app j' f₁) := by
  obtain ⟨μ,Y,_,η,ℓ,R,M,g,r,t,k,w,_,_,my,s,_,y⟩ := letter.frame h l bank x o dt
  have sq := (h.book.section l.1 m).1
  obtain ⟨T,j',a,e,neg,pos⟩ := s.action l y.1 root ht.tower sq (ht.subset a₀.levelsOk sq) my
  have d := ht.size.1.1.1
  have ed := d _ (d _ (d _ ht.high _ ht.room.lower) _ ht.target) _ ht.lower
  have mδ := ht.levelsOk.ordinals ht.size.1.1 (at_top _ _) _ ed
  refine ⟨_,_,_,_,_,_,_,r,_,_,t,k,w,s,a,e,neg,pos,a.fixesWoodin s l root ht.tower y.1 mδ,
    e.carry plan,?_⟩
  intro w b h₀ guard₀
  obtain ⟨D,_,_,_,_,edge,child⟩ := a.respond s l root ht.tower
    (segmentTower.rankAtCard ht.size ht.levelsOk) y.1 mδ b h₀ guard₀
  exact ⟨D,_,_,_,_,edge,child,child.carry plan⟩

end IU13B2.Dyadic.InternalTree.Loom
