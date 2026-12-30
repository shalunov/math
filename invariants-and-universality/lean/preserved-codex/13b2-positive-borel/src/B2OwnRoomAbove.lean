import B2OwnRoomResponse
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



theorem issuedArena.aboveAll (a : issuedArena G a₀ ξ) (params : List V.obj) :
    ∃ χ H K Y η, axisHeights V δ ξ χ H K Y η ∧ ampleCarrier V δ a₀.H (V.app H χ) ∧
      ∀ b ∈ params, V.mem b (V.app H χ) ∧ (V.Ordinal b → V.mem b η) := by
  obtain ⟨θ,R,o,v,m,l⟩ := finite_parameters_above V params a.height
  have w := a.woodin
  have t := a.above
  obtain ⟨K,Y,η,h,i⟩ := regularRoom.above o (o.1 _ v _ (a.height.1 _ t _ w.1.2.1))
  have y := h.rank.ord
  have e := ord_mem y h.lower
  have k := h.rank.infinite
  obtain ⟨_,ρ,b,_,_,r,q⟩ := fixedRegularBoundary y k
  have d := Fragment.regular b r
  obtain ⟨χ,g,u⟩ := scaleLadder.build y k d (d.1.1.1 _ q _ k)
  obtain ⟨H,c⟩ := levels.exists_of_ordinal u.height
  have j := e.1 _ i _ v
  have dc := y.1 _ (y.1 _ h.lower _ j) _ t
  have up := u.height.1 _ u.high
  refine ⟨_,_,_,_,_,⟨w,t,j,h,u.high,⟨u.card,up _ k⟩,c,u.bounded,u.closed⟩,
    u.ample c w.1 a₀.levelsOk (d.1.1.1 _ q _ dc) (up _ dc),?_⟩
  intro x p
  exact ⟨u.contains c m (up _ (y.1 _ h.lower _ i)) _ (l _ p),
    fun x₁ => e.1 _ i _ (ordinal_in_actual_rank o m (at_top _ _) x₁ (l _ p))⟩

theorem issuedArena.initial (a : issuedArena G a₀ ξ)
    (h : axisHeights V δ ξ χ H K Y η) (s : ampleCarrier V δ a₀.H (V.app H χ)) :
    ∃ i, storedCut V (V.app H χ) (V.app H χ) i δ a₀.H a.κ a.ρ ∧
      ∀ x, V.mem x (V.app H χ) → V.app i x = x := by
  obtain ⟨i,b,t⟩ := elementary_self_arrow V (V.app H χ)
  have fix (x) (p : V.mem x (V.app H χ)) := map_at b.1 (t x p)
  have y := h.size.1.1
  have v := h.levelsOk.trans y (at_top _ _)
  have j := y.1 _ (y.1 _ (y.1 _ h.high _ h.room.lower) _ h.target) _ h.lower
  have m := h.levelsOk.ordinals y (at_top _ _) _ j
  exact ⟨i,⟨⟨s,v,v,b,m,fix _ m,h.tower,segmentTower.rankAtCard h.size h.levelsOk,s.smallRoster⟩,
    a.wide,a.below,a.sep,s.contains _ (column_level a₀.levelsOk a.below),
    stageLevel.inLarger s.large s.base a.below s.contains,
    fun _ p => fix _ (v _ (v _ (v _ m _ a.below) _ a.sep) _ p)⟩,fix⟩

end IU13B2.Dyadic.InternalTree.Loom
