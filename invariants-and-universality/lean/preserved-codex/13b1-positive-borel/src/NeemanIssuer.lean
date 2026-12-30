import NeemanShiftedCarrier
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}}

variable {Q Z Y N X T R P G j i π σ κ E F ρ L I V B D J α H A e : M.obj}

/-- Apply the bounded agreement of the two original maps and models
before the shift. The image chart and all of its labels are reconstructed. -/
theorem selected_issuer_anchor
    (c : Shifted M Q σ κ ρ E F T R P G)
    (q : Local M Q) (hx : Stage M X)
    (pred : Elementary M Z Q π) (tz : M.isTrans Z) (wz : M.mem M.omega Z)
    (ultra : Elementary M Z N i) (outer : Elementary M N P j)
    (issuer : Elementary M Y X σ) (sx : M.mem σ X)
    (old : RegularCut M Y ρ J D) (wr : M.mem M.omega ρ) (sy : M.mem (M.succ ρ) Y)
    (src : History M N α H) (ha : M.atPair H α A) (sn : M.mem (M.succ α) N)
    (drop : M.mem ρ α) (low : M.atPair H ρ D)
    (me : M.Map e M.omega A) (onto : M.Onto e M.omega A)
    (rect : Rectangles M Q (M.app σ κ) (M.app σ E) (M.app σ F))
    (kq : M.mem (M.app σ κ) Q) (lq : M.mem (M.app σ L) Q)
    (ky : M.mem κ Y) (ly : M.mem L Y) (tl : M.isTrans L) (ey : M.mem E Y)
    (chart : LowTerms M Y κ L ρ E V)
    (same : AgreeOn M X Q (M.app σ κ) (M.app σ L))
    (vy : M.mem V Y) (by' : M.mem B Y) (fy : M.mem F Y) (iy : M.mem I Y)
    (m : M.Map I V B) (o : M.Onto I V B) (t : M.isTrans B)
    (read : BinaryRecord M F I)
    (db : M.sub D B) (rb : M.mem ρ B)
    (agree : ∀ f d, M.mem f Y → PartialFunctionOn M κ L f d →
      M.mem f Z ∧ M.app π f = M.app σ f)
    (copy : ∀ f a x, M.mem f Z → M.mem a ρ → M.atPair I (M.ordered f a) x →
      M.atPair G (M.ordered (M.app π f) (M.app σ a)) (M.app j x)) :
    Selected M P A e D ρ (M.app σ ρ) (M.app σ D) σ j α H ∧
      M.sub A P ∧ M.mem D A ∧ M.mem ρ A ∧ M.mem (M.app σ ρ) P := by
  have ty := old.hist.trans
  have hy := hx.toLocal.down issuer ty (ty _ old.hist.height _ wr)
  have w := agrees_chart (image_chart issuer hy.toFiniteCore hx.trans ky ly old.hist.height ey vy chart) same
  obtain ⟨S,s⟩ := M.cut Y (push κ (M.env L))
    (fun v => ∃ d, PartialFunctionOn M (v 1) (v 2) (v 0) d)
    (by unfold PartialFunctionOn LevyGraph; sets16410)
  change ∀ f, M.mem f S ↔ M.mem f Y ∧ ∃ d, PartialFunctionOn M κ L f d at s
  have g f (fs : M.mem f S) : M.mem f Z ∧ M.app π f = M.app σ f := by
    obtain ⟨fy',d,p⟩ := (s _).mp fs
    exact agree _ _ fy' p
  have small x (p : M.mem x D ∨ x = ρ) :
      ∃ f a, M.mem f S ∧ M.mem a ρ ∧ M.atPair I (M.ordered f a) x := by
    obtain ⟨u,uv,rfl⟩ := o x (p.elim (db x) (fun a => a.symm ▸ rb))
    obtain ⟨f,a,d,_,u',v',pf,_,_,rfl⟩ := (chart _).mp uv
    exact ⟨_,_,(s _).mpr ⟨u',d,pf⟩,v',(m.2 _ uv).2⟩
  have h := selected_rank_anchor c.toCarrier q hx pred tz wz ultra outer issuer sx old wr sy
    src ha sn drop low me onto rect kq lq (issuer.map_trans hx.trans ly tl) w
    vy by' fy iy m o t read small (fun f fs => (g f fs).2)
      (fun f a x fs => copy f a x (g f fs).1)
  have ra := (src.read (at_top _ _) ha (src.trans _ src.height _ drop)).mpr
    ⟨_,drop,_,low,old.ordinals⟩
  obtain ⟨_,_,_,_,_,_,ek,_,eq,_,_⟩ := h.anchor
  exact ⟨h,h.stage.trans _ h.inside,(src.below (at_top _ _) ha drop low).1,
    ra,h.stage.trans _ h.strict _ (eq ▸ (ek.1.2 _ ra).1)⟩

end IU13B1.Neeman
