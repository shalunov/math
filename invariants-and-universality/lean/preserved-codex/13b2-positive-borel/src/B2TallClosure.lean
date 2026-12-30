import B2TallTruth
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


theorem segmentTower.rankAtCard (h : uncountableHeight V κ) (v : levels V κ H) :
    segmentTower V (V.app H κ) V.omega := by
  intro α a o w r D _ d
  have b := h.inside v o a
  obtain ⟨L,l⟩ := v.restrict h.1.1 b
  have t := rowLimit.card (stageRegular.rankAtCard h v a o r).1 l w
  rw [(h.row v).identify b d,v.agree l h.1.1 (below_top b) (at_top _ _)]
  refine ⟨t.tower,?_⟩
  intro k m p
  have e := ordinal_in_actual_rank o l (at_top _ _) p m
  refine ⟨e,?_⟩
  intro C _ c
  rw [(h.row v).identify (h.1.1.1 _ b _ e) c,v.agree l h.1.1 (below_top b) (below_top e)]
  exact ⟨column_level l e,t.level e⟩

theorem segmentTower.imageAtCard (h : uncountableHeight V η) (v : levels V η H)
    (e : Elementary V (V.app H η) X i) (t : V.isTrans X) : segmentTower V X V.omega := by
  have f := innerEmbedding.ofFull e (v.trans h.1.1 (at_top _ _)) t
  have w := h.omega v
  have z : segmentTower V X (V.app i V.omega) :=
    (f.read (segmentTower.ticket V) (V.env V.omega) (fun _ => w)).mp (segmentTower.rankAtCard h v)
  rwa [(actual_selected_omega_fixed e f.tx t w).1] at z

theorem foldLaw.segmentAtCard (h : uncountableHeight V η) (v : levels V η H)
    (l : rowLimit V θ L) (wθ : V.mem V.omega θ) (bθ : V.sub (V.app L θ) (V.app H η))
    (cθ : V.Cofinality θ θ) : foldLaw V (V.app L θ) V.omega := by
  intro k a o D d Z z j _ Q _ r
  have t := widthGuard.upAtCard h v o (bθ _ a) (widthGuard.enlarge l a r.1 _)
  obtain ⟨Y,i,π,u,m,e,q,b,c,f,w,p,s,y⟩ := r.hull o ⟨t.1,.inr t.2.1⟩
  obtain ⟨g,n,sur⟩ := V.onto_of_small y ⟨_,w⟩
  have ym := wideTrans (ordinal_in_actual_rank l.ord l.levelsOk (at_top _ _) o a) cθ l.levelsOk y u
  refine ⟨Y,ym,i,l.function d ym m,π,l.function ym z b.1,
    g,l.function a ym n,u,m,foldCount.iff.mpr e,foldCount.iff.mpr q,
    foldTruth.regularAtCard h v l wθ bθ ym z b,c,f,w,p,s,n,?_⟩
  intro x m₀
  obtain ⟨a,j,rfl⟩ := sur _ m₀
  exact ⟨a,j,(n.2 _ j).2⟩

theorem foldCap.rankAtCard (h : uncountableHeight V η) (v : levels V η H) :
    foldCap V (V.app H η) V.omega := by
  intro k m o r
  have t := widthGuard.upAtCard h v o m r
  have w := h.inside v o m
  obtain ⟨L,l⟩ := v.restrict h.1.1 w
  have e := inaccessible_rank_enumeration t l
  rw [← v.agree l h.1.1 (below_top w) (at_top _ _)] at e
  obtain ⟨f,u,_,a⟩ := e
  obtain ⟨S,d⟩ := V.relate (V.app H k) k (V.env f)
    (fun s => V.atPair (s 2) (s 1) (s 0)) (by sets16410)
  change V.Rel (V.app H k) k S (fun x y => V.atPair f y x) at d
  obtain ⟨p,b,y⟩ := select d (by
    intro x z
    obtain ⟨c,q,rfl⟩ := a _ z
    exact ⟨c,q,(u.2 _ q).2⟩)
  have q := column_level v w
  refine ⟨_,q,(h.row v).level w,v.trans h.1.1 (below_top w),v.ordinals h.1.1 (below_top w),
    p,(h.row v).function q m b,b,(foldInj.iff b).mpr ?_⟩
  intro x z l₁ l₂ eq
  exact (map_at u (y _ l₁)).symm.trans ((congrArg (V.app f) eq).trans (map_at u (y _ l₂)))

theorem foldCap.segmentAtCard (h : uncountableHeight V η) (v : levels V η H)
    (l : rowLimit V θ L) (wθ : V.mem V.omega θ) (m : V.mem (V.app L θ) (V.app H η))
    (r : stageRegular V (V.app H η) θ) (a : V.mem θ (V.app H η)) 
    (d : stageLevel V (V.app H η) θ (V.app L θ)) : foldCap V (V.app L θ) V.omega := by
  intro k u o z
  have b := v.trans h.1.1 (at_top _ _) _ m _ u
  obtain ⟨Q,q,s,t,y,p,_,f,g⟩ := foldCap.rankAtCard h v k b o (widthGuard.enlarge l u z _)
  obtain ⟨e,j⟩ := ((segmentTower.rankAtCard h v θ a l.ord wθ r _ m d).2 _ u o).2 _ q s
  exact ⟨Q,e,j,t,y,p,l.function e u f,f,g⟩

theorem segmentClosure.rankAtCard (h : uncountableHeight V κ) (v : levels V κ H) :
    segmentClosure V (V.app H κ) V.omega := by
  intro θ m o e r D b d
  have t := h.inside v o m
  obtain ⟨L,s'⟩ := v.restrict h.1.1 t
  have y := ((h.row v).identify t d).trans (v.agree s' h.1.1 (below_top t) (at_top _ _))
  subst D
  have g := stageRegular.rankAtCard h v m o r
  have l := rowLimit.card g.1 s' e
  exact ⟨s'.ordinals o (at_top _ _) _ e,
    foldLaw.segmentAtCard h v l e (v.trans h.1.1 (at_top _ _) _ b) g,
    foldCap.segmentAtCard h v l e b r m d,l.tower,(chartBase.regular e g s').insert,l.ranges⟩

theorem segmentClosure.imageAtCard (h : uncountableHeight V κ) (v : levels V κ H)
    (e : Elementary V (V.app H κ) X i) (t : V.isTrans X) :
    segmentClosure V X V.omega := by
  have f := innerEmbedding.ofFull e (v.trans h.1.1 (at_top _ _)) t
  have w := h.omega v
  have z : segmentClosure V X (V.app i V.omega) :=
    (f.read (segmentClosure.ticket V) (V.env V.omega) (fun _ => w)).mp (segmentClosure.rankAtCard h v)
  rwa [(actual_selected_omega_fixed e f.tx t w).1] at z

end IU13B2.Dyadic.InternalTree.Loom
