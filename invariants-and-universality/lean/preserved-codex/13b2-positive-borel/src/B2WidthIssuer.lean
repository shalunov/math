import B2WidthRanks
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


theorem localMove.inaccessibleSupport (r : localMove V δ W H κ ℓ θ R Y j A)
    (v : levels V η U) (h : Inaccessible V η) (e : A = V.app U η) (k : V.mem κ η)
    (l : Inaccessible V ℓ) (d : rawFactor r i) :
    ∀ x, V.mem x (V.app W ℓ) → V.mem x r.T ∧ V.app i x = x := by
  have a := r.issuer
  have s' : V.sub η A := e.symm ▸ v.ordinals h.1.1 (at_top _ _)
  have w := stageLevel.root a.h a.v h.1.1 (rank_subset_mem a.v a.ax s')
  have u := a.v.agree v a.h.1.1 (below_top w) (at_top _ _)
  have b := a.reaches (e.trans u.symm) k w
  have q : stageTower V A := e.symm ▸ stageTower.rank h v
  have qa := (stageTower.shift r.step r.before r.after (s' _ k)).mp q
  have t := a.el.map_trans a.ty (issuer_below a _ a.ax) r.before
  obtain ⟨L,z⟩ := a.v.restrict a.h.1.1 a.ellδ
  have y := a.v.agree z a.h.1.1 (below_top a.ellδ) (at_top _ _)
  rw [y] at b ⊢
  exact qa.fullBelow d.el r.after t l z b (d.support (r.before _ (s' _ k)))

theorem localMove.inaccessibleExact (r : localMove V δ W H κ ℓ θ R Y j A)
    (v : levels V η U) (h : Inaccessible V η) (e : A = V.app U η) (k : V.mem κ η)
    (l : Inaccessible V ℓ) : exactStrength V δ W ℓ r.T := by
  have a := r.issuer
  obtain ⟨i,d⟩ := r.raw
  have y : V.sub (V.app W ℓ) r.T := fun _ p => (r.inaccessibleSupport v h e k l d _ p).1
  obtain ⟨x,b,n⟩ := r.ceiling v h e k l
  have sm := (a.v.2 _ (below_top (inaccessible_no_last_rank a.h _ a.ellδ)) _).mpr
    ⟨ℓ,at_top _ _,b⟩
  refine ⟨l,a.ellδ,y,⟨x,sm,n⟩,?_⟩
  intro β bd
  constructor
  · intro sub
    exact (ord_compare l.1.1 (ord_mem a.h.1.1 bd)).resolve_right
      (fun w => n (sub _ ((a.v.2 _ (below_top bd) _).mpr ⟨ℓ,w,b⟩)))
  intro s z t
  obtain ⟨i,w,u⟩ := (a.v.2 _ (below_top bd) _).mp t
  exact y _ ((a.v.2 _ (below_top a.ellδ) _).mpr ⟨_,s _ w,u⟩)

end IU13B2.Dyadic.InternalTree.Loom
