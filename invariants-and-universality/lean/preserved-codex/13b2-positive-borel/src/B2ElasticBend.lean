import B2ElasticOther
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


theorem bookAhead.bends
    (h : bookAhead G a₀ d X τ W A j i L f β P R c Z U)
    (l : Inaccessible V δ) (hit : V.atPair U μ Y)
    (sym : fullSymbol G c) :
    ∃ S D T, playRow V G.C A (V.app W τ) j (plusThree V j) S D T ∧
      bendsAt V S (sharpTag V) j (V.ordered X f) δ μ V.omega c := by
  obtain ⟨S,D,T,_,row,save,_⟩ := h.saved
  have s := a₀.levelsOk
  have o := l.1.1
  obtain ⟨_,diag,_⟩ := h.base.expose l s row
  have sub := diag.contains
  have tr : V.isTrans S := by
    obtain ⟨_,v,rfl⟩ := row.localRank
    exact v.trans row.height (at_top _ _)
  have level {ν C} (r : V.mem ν δ) (t : stageLevel V S ν C) : C = V.app a₀.H ν :=
    t.agrees tr (fun _ m => sub _ (s.mono o (at_top _ _) r _ m)) s o r
  have large {ν} (r : V.mem ν δ) (g : widthGuard V S V.omega ν) :=
    widthGuard.up l s (ord_mem o r) (s.ordinals o (at_top _ _) _ r) (g.narrow sub)
  refine ⟨_,_,_,row,?_⟩
  intro σ sd a ρ rd sr b w ws mw hw χ cw A₁ _ e₁ E _ e₂ J _ e₃ C _ e₄ z _ zm good Y₁ ym test
  have wd := o.1 _ sd _ ws
  have md := o.1 _ wd _ mw
  have cd := o.1 _ wd _ cw
  obtain rfl := level sd e₁
  obtain rfl := level rd e₂
  obtain rfl := level md e₃
  obtain rfl := level cd e₄
  have h₀ := (save.recognize s l h.base row sym zm cd).mpr good
  refine h.anotherTape l (large sd a) (large rd b) sd rd sr hit ?_ ym ws mw
    (hw.narrow (fun _ x => sub _ (s.mono o (at_top _ _) rd _ x))) h₀ cw
  intro α u k t
  have d := o.1 _ md _ k
  have q := ((save.2 _ _).mp t).2.2.1
  exact test _ (sub _ (rank_map_mem l s (rank_omega_mem l s) (column_level s d) q))
    (fixedMapUp (s.mono o (below_top md) k) q) ((save.recognize s l h.base row sym q d).mp t)

end IU13B2.Dyadic.InternalTree.Loom
