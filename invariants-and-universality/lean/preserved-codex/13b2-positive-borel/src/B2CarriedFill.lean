import B2CarriedMarked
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


theorem bookAhead.fill
    (bank : bookAhead G a₀ d X τ W A₀ j i L f β P R' Z₂ Z₁ U)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (sym : entrySymbol G c)
    (u₀ : V.sub (V.app a₀.H δ) D) (r : V.isTrans D)
    (pr : proposedWord V D (readKit G) c m ν p k n u v N)
    (fw : V.sub f w) (tag : V.atPair K (V.ordered w m) j) :
    ∃ χ, V.mem χ δ ∧ ∃ z, V.mem z D ∧ V.atPair R' χ z ∧
      letterRequest V D (readKit G) c m ν p k n u v N χ z := by
  have mj := ((h.book.upper _ _ _).mp tag).2.1
  have nd := (h.book.upperRow pr.tag tag).2.1
  obtain ⟨χ,a,cd,nc,y,_⟩ := a₀.highRank l mj nd
  have o := l.1.1.1
  have s := a₀.levelsOk
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y (s.trans o (below_top cd))
  have small : V.mem N (V.app a₀.H χ) := by
    rw [pr.tag] at y
    exact (split (split y).2).2
  obtain ⟨H₁,v₁⟩ := s.restrict o cd
  have e := s.agree v₁ o (below_top cd) (at_top _ _)
  have d₁ := s.agree v₁ o (below_top cd) (below_top nc)
  have base := stageLevel.inLarger l.1 s cd u₀
  have sub := u₀ _ (column_level s cd)
  have cell₁ := carriedCell.make (D:=D) G a v₁ nc (e ▸ small)
    (e ▸ sub) (d₁ ▸ u₀ _ (column_level s nd))
    (d₁ ▸ stageLevel.inLarger l.1 s nd u₀) (e ▸ base)
  obtain ⟨z,cell⟩ := cell₁
  have ink := bank.marked h l.1 sym u₀ r pr fw tag cd cell
  obtain ⟨_,_,_,_,_,save,_⟩ := bank.saved
  have az := (sharp_ambient_ordered_mem_fields (s.trans o (at_top _ _)) (save.1 _ ink)).2
  exact ⟨χ,cd,z,u₀ _ az,ink,pr,cell,_,sub,base,y⟩

end IU13B2.Dyadic.InternalTree.Loom
