import UpperRankFactorInputs
import UpperRankLowRepresentatives
import RelayNativeFiniteFactorMount
import IU13BWStrong

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {κ H : M.obj}
variable (h : Inaccessible M κ) (v : levels M κ H)
local notation "V" => rankModel h v

/-- Restrict the original strength witness to the exact smaller source level
by the genuine nonordinal finite factor, then collapse internally. All
rank and low-capture hypotheses of the factor mount are proved here. -/
theorem rank_strength_from_ambient
    (δ A c l : (V).obj) (δκ : M.mem δ.val κ)
    (id : Inaccessible M δ.val) (cd : M.mem c.val δ.val)
    (ωc : M.mem M.omega c.val) (cl : M.mem c.val l.val)
    (ld : M.mem l.val δ.val) (small : ∀ W, levels M δ.val W → M.sub A.val (M.app W δ.val))
    (old : StrongBelow M δ.val A.val c.val) :
    Strength V δ A c l := by
  intro θ ordV dθ
  have ordθ := (ordinal_iff h v θ).mp ordV
  have θκ : M.mem θ.val κ := by
    obtain ⟨q,qκ,smallθ⟩ := rank_member_small h v θ.property
    rcases ord_compare ordθ h.1.1 with sub|below
    · exact (smaller h.1 qκ (ZFCModel.trans (sub_bound sub) smallθ)).elim
    · exact below
  have δθ : M.mem δ.val θ.val := dθ
  let w := M.succ l.val
  let cut := supportCutoff w
  have wd : M.mem w δ.val := inaccessible_succ_mem id ld
  have w₁ := inaccessible_succ_mem id wd
  have w₂ := inaccessible_succ_mem id w₁
  have cutd : M.mem cut δ.val := inaccessible_succ_mem id w₂
  have ww₁ : M.mem w (M.succ w) := at_top _ _
  have wcut : M.mem w cut := (ord_mem id.1.1 cutd).1 _ (at_top _ _) _
    ((ord_mem id.1.1 w₂).1 _ (at_top _ _) _ ww₁)
  have lw : M.mem l.val w := at_top _ _
  have lcut : M.mem l.val cut := (ord_mem id.1.1 cutd).1 _ wcut _ lw
  have wκ := h.1.1.1 _ δκ _ wd
  have cutκ := h.1.1.1 _ δκ _ cutd
  have ωl := (ord_mem id.1.1 ld).1 _ cl _ ωc
  have ωw := (ord_mem id.1.1 wd).1 _ lw _ ωl
  have wθ := ordθ.1 _ δθ _ wd
  obtain ⟨H',N,j,v',tn,el',ax',cx',fix,jump',low',sgn'⟩ :=
    old cut ((ord_mem id.1.1 cutd).1 _ lcut _ cl) cutd κ h.1.1 δκ
  have level (a : M.obj) (ak : M.mem a (M.succ κ)) : M.app H a = M.app H' a :=
    v.agree v' h.1.1 (at_top _ _) ak
  have el : Elementary M (M.app H κ) N j := by rw [level _ (at_top _ _)]; exact el'
  have lowCut : M.sub (M.app H cut) N := by rw [level _ (below_top cutκ)]; exact low'
  have jump : M.mem l.val (M.app j c.val) :=
    el'.map_trans tn cx' (ord_mem id.1.1 cd).1 _ jump' _ lcut
  have sg (x : M.obj) (hx : M.mem x (M.app H l.val)) :
      M.mem x A.val ↔ M.mem x (M.app j A.val) :=
    sgn' _ (by
      rw [← level _ (below_top cutκ)]
      exact v.mono h.1.1 (below_top cutκ) lcut _ hx)
  let U₀ := M.app H θ.val
  let L := M.app H w
  let X := M.app H κ
  have xθ : M.mem U₀ X := (v.2 _ (at_top _ _) _).mpr ⟨_,θκ,fun _ a => a⟩
  have lX : M.mem L X := (v.2 _ (at_top _ _) _).mpr ⟨_,wκ,fun _ a => a⟩
  have tx := v.trans h.1.1 (at_top _ _)
  have tθ := v.trans h.1.1 (below_top θκ)
  have cθ : M.mem c.val U₀ := v.ordinals h.1.1 (below_top θκ) _ (ordθ.1 _ δθ _ cd)
  have eω := M.laws.infinity.1.1
  have eθ : M.mem M.empty U₀ := tθ _ cθ _ ((ord_mem id.1.1 cd).1 _ ωc _ eω)
  have fixNat (n : M.obj) (hn : M.mem n M.omega) : M.app j n = n :=
    fix _ ((ord_mem id.1.1 cd).1 _ ωc _ hn)
  obtain ⟨G,C,I,F,gm,roster,cR,cRead,powers,table,covered⟩ :=
    actual_nonordinal_low_seed_table h v el tn θκ wθ ωw fixNat lowCut
  have covered' (n z : M.obj) (nn : M.mem n M.omega) (zm : M.Map z n L) :
      M.mem z N ∧ M.mem z (M.app j (M.app G n)) :=
    ⟨(covered _ _ nn zm).1,(covered _ _ nn zm).2.1⟩
  have range (n : M.obj) (hn : M.mem n M.omega) : M.mem (M.app G n) C :=
    (cRead _).mpr ⟨n,hn,rfl⟩
  have mapG : M.Map G M.omega C := ⟨gm.1,fun i hi => ⟨range _ hi,(gm.2 _ hi).2⟩⟩
  obtain ⟨oldLow,oldImages⟩ := actual_nonordinal_factor_captures h v el tn θκ wθ ωw
    gm roster covered' (fixNat _ eω)
  obtain ⟨K,_,kr⟩ := full_source_function_roster M C X U₀
  have ranks := actual_factor_rank_inputs h v xθ cR gm range kr
  have nameBound (k n S : M.obj) (kk : M.mem k M.omega) (nn : M.mem n M.omega)
      (s : ∀ f, M.mem f S ↔ M.Map f (M.app G k) U₀)
      (m : M.obj) (mm : M.Map m n S) : M.mem m X := by
    have eq : S = M.app K (M.app G k) := M.laws.ext _ _ (fun f => (s f).trans
      ((kr _ (range _ kk) _).trans (and_iff_right_of_imp (ranks.rankFunctions _ kk _))).symm)
    exact ranks.rankNames _ _ kk nn _ (eq ▸ mm)
  obtain ⟨K',R,R',Q,U,J,T,b,km,kread,rr,rr',qm,image,be,elU,apps,cm,co,ci,tT,iso⟩ :=
    native_finite_factor_mount h v el tx tn (fun _ x => x) (h.1.1.1 _ δκ _ cd) ωc xθ fix table
      powers gm (fun n nn f => (roster _ nn _).trans supportMap_iff.symm) range (fun n z nn zm => (covered' _ _ nn zm).2)
      xθ tθ eθ ranks.rankFunctions nameBound ranks.rankTuples
      (fun n S nn s => (ranks.rankCodes n S nn s).2)
      (fun n S _ _ r nn s t => ranks.rankRelations n S nn s r _ t) oldImages
  have tRank := actual_cutoff_transitive_target_rank h v cR xθ lX mapG km
    (fun d dc f fc => ((kread _ dc _).mp fc).2)
    (fun r rR => let u := (rr' _).mp rR; ⟨(rr _).mp u.1,u.2⟩)
    qm image cm co tT
  obtain ⟨LF,lf⟩ := v.restrict h.1.1 θκ
  have row (i : M.obj) (hi : M.mem i (M.succ θ.val)) : M.app H i = M.app LF i :=
    v.agree lf h.1.1 (below_top θκ) hi
  have rowθ := row _ (at_top _ _)
  have roww := row _ (below_top wθ)
  have rowl := row _ (below_top (ordθ.1 _ δθ _ ld))
  have aθ : M.mem A.val U₀ := by
    obtain ⟨W,lv⟩ := v.restrict h.1.1 δκ
    exact (v.2 _ (below_top θκ) _).mpr ⟨_,δθ,by
      rw [v.agree lv h.1.1 (below_top δκ) (at_top _ _)]
      exact small _ lv⟩
  refine actual_compacted_strength_witness h v θκ ordθ δθ ld cl lf lw wθ
    (show Elementary M (M.app LF θ.val) U J by rw [←rowθ]; exact elU) (fun x hx => apps _ (show M.mem x (M.app H θ.val) by rwa [rowθ]))
    (by rw [←rowθ]; exact aθ) (by rw [←rowθ]; exact cθ)
    (by rw [←roww]; exact fun x hx => (be _).mpr (oldLow _ hx))
    cm co ci tT tRank iso fix jump
    (fun x hx => sg _ (rowl.symm ▸ hx))

end IU13B2.Dyadic.InternalTree.Loom.RankSets
