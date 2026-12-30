import B2OwnReplyComplete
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



/-- A place to issue the next edge, with a strict upper bound fixed
    by the previous return. Both the proposed word and table fit here. -/
def letterSpace (V : ZFCModel.{0}) (X μ N Z ℓ : V.obj) :=
  ∃ η A, V.mem η ℓ ∧ V.mem μ η ∧ Inaccessible V η ∧ V.mem A X ∧
    stageLevel V X η A ∧ V.mem N A ∧ V.mem Z A

theorem upperPath.reserveLetter (p : upperPath V D X i δ a₀.H) (l : Woodin V δ)
    (r : carriedCell V X t μ N χ z) (mark : ∃ C, V.mem C X ∧ stageLevel V X χ C ∧ V.mem Z C)
    (cd : V.mem χ δ) (bound : V.mem θ δ) :
    ∃ w, V.mem θ w ∧ V.mem χ w ∧ V.mem μ w ∧ V.mem w δ ∧ Inaccessible V w ∧
      letterSpace V X μ N Z w := by
  obtain ⟨mc,_,_,_,_,_,C,e,u,yn,_⟩ := r
  obtain ⟨C',e',u',zy⟩ := mark
  obtain ⟨η,ce,ed,h,_⟩ := a₀.highCover l cd
  obtain ⟨w,b,wd,ew,s,_⟩ := a₀.highRank l
    (a₀.levelsOk.ordinals l.1.1.1 (at_top _ _) _ bound) ed
  have tw := ordinal_in_actual_rank l.1.1.1 a₀.levelsOk (below_top wd) (ord_mem l.1.1.1 bound) s
  have dt : V.mem δ X := p.fixed ▸ (p.arrow.1.2 _ p.height).1
  obtain ⟨A,v,g,tr,_,j⟩ := p.tower.1 _ (p.target _ dt _ ed) h.1.1
  have me := h.1.1.1 _ ce _ mc
  exact ⟨w,tw,b.1.1.1 _ ew _ ce,b.1.1.1 _ ew _ me,wd,b,
    η,A,ew,me,h,v,g,tr _ (j _ ce _ e u) _ yn,tr _ (j _ ce _ e' u') _ zy⟩

end IU13B2.Dyadic.InternalTree.Loom
