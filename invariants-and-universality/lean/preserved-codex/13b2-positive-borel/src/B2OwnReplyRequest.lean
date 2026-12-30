import B2OwnReplyReply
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



theorem firstBook.lowerCell
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (u₀ : V.sub (V.app a₀.H δ) D) (tr : V.isTrans D)
    (reply : V.atPair L (V.ordered f (V.ordered ν Y)) j) (hit : V.atPair Y c Z₀) :
    ∃ χ, V.mem χ δ ∧ ∃ z, V.mem z D ∧ lowerRequest V D (readKit G) ν Y χ z := by
  have s := a₀.levelsOk
  have ar := h.arena
  obtain ⟨_,tj,t⟩ := h.book.replyLevel reply
  have base : playBase G δ (V.ordered X f) τ W A₀ :=
    ⟨ar.rank,ar.lower,ar.woodin,t.pushed s hit,ar.inputs⟩
  obtain ⟨_,_,_,_,_,cells⟩ := t.values base l.1 s (plusThree.ordinal ar.large.matching.1)
    (below_top (below_top (at_top _ _))) tj
  have v := ((h.book.reply _ _ _).mp reply).2.1
  obtain ⟨χ,a,cd,nc,y,_⟩ := a₀.highRank l v t.1
  have o := l.1.1.1
  have low := (sharp_ambient_ordered_mem_fields (s.trans o (below_top cd)) y).2
  obtain ⟨H₁,v₁⟩ := s.restrict o cd
  have d₀ := s.agree v₁ o (below_top cd) (at_top _ _)
  have d₁ := s.agree v₁ o (below_top cd) (below_top nc)
  have st := stageLevel.inLarger l.1 s cd u₀
  have col := u₀ _ (column_level s cd)
  have vn := u₀ _ (column_level s t.1)
  have gn := stageLevel.inLarger l.1 s t.1 u₀
  obtain ⟨z,cell⟩ := carriedCell.make (D:=D) G a v₁ nc (d₀ ▸ low)
    (d₀ ▸ col) (d₁ ▸ vn) (d₁ ▸ gn) (d₀ ▸ st)
  have zm := (cell.read l.1 s cd u₀ tr).2.2.1
  have dz := u₀ _ (rank_map_mem l.1 s (rank_omega_mem l.1 s) (column_level s cd) zm)
  exact ⟨_,cd,_,dz,cell,_,vn,gn,cells⟩


end IU13B2.Dyadic.InternalTree.Loom
