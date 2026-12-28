import SharpMarkedOrdinals
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

theorem sharp_marked_histories_overlap {a b F G Par : V.obj} (oa : V.Ordinal a) (ob : V.Ordinal b)
    (hf : relativeHistory V (sharpMarkedDefBase V Par) a F)
    (hg : relativeHistory V (sharpMarkedDefBase V Par) b G) :
    ∀ i x y, V.atPair F i x → V.atPair G i y → x = y := by
  obtain ⟨_,_,rfl,mf,rf⟩ := hf
  obtain ⟨_,_,rfl,mg,rg⟩ := hg
  let diff (F G i : V.obj) := ∃ x y, V.atPair F i x ∧ V.atPair G i y ∧ x ≠ y
  have df : V.D (fun s => diff (s 1) (s 2) (s 0)) := by
    unfold diff
    apply D.some
    apply D.some
    exact (D.atPair V 3 2 1).both ((D.atPair V 4 2 0).both ((D.equal V 1 0).neg))
  obtain ⟨B,rb⟩ := V.cut (V.succ a) (push F (V.env G))
    (fun s => diff (s 1) (s 2) (s 0)) df
  change ∀ i, V.mem i B ↔ V.mem i (V.succ a) ∧ diff F G i at rb
  intro i x y xf yg
  by_contra no
  have ib := (rb i).mpr ⟨(pair_domain mf xf).1,x,y,xf,yg,no⟩
  obtain ⟨n,hn,least⟩ := V.laws.foundation B (nonempty_set ib)
  obtain ⟨nA,u,v,uf,vg,ne⟩ := (rb n).mp hn
  have nB := (pair_domain mg vg).1
  have osa := sharp_succ_ordinal oa
  have osb := sharp_succ_ordinal ob
  have agree (j p q : V.obj) (hj : V.mem j n) (fp : V.atPair F j p) (gq : V.atPair G j q) :
      p = q := Classical.byContradiction fun e =>
    least _ hj ((rb _).mpr ⟨osa.1 _ nA _ hj,p,q,fp,gq,e⟩)
  apply ne
  have p := rf _ _ uf
  have q := rg _ _ vg
  by_cases e : ∃ z, V.mem z n ∧ n = V.succ z
  · obtain ⟨z,zn,ez⟩ := e
    have fp := (mf.2 _ (osa.1 _ nA _ zn)).2
    have gp := (mg.2 _ (osb.1 _ nB _ zn)).2
    have uv := agree _ _ _ zn fp gp
    obtain ⟨W,_,uniq⟩ := sharp_marked_def_base_exists_unique V Par (V.app F z)
    exact (uniq u (p.1 _ _ zn ez fp)).trans (uniq v (uv.symm ▸ q.1 _ _ zn ez gp)).symm
  · have p' := p.2 e
    have q' := q.2 e
    apply V.laws.ext
    intro z
    constructor
    · intro zu
      obtain ⟨j,w,jN,fw,zw⟩ := (p' _).mp zu
      have gw := (mg.2 _ (osb.1 _ nB _ jN)).2
      exact (q' _).mpr ⟨j,_,jN,gw,agree _ _ _ jN fw gw ▸ zw⟩
    · intro zv
      obtain ⟨j,w,jN,gw,zw⟩ := (q' _).mp zv
      have fw := (mf.2 _ (osa.1 _ nA _ jN)).2
      exact (p' _).mpr ⟨j,_,jN,fw,(agree _ _ _ jN fw gw).symm ▸ zw⟩

theorem sharp_marked_last_monotone {Par a A b B : V.obj} (oa : V.Ordinal a) (ob : V.Ordinal b)
    (ha : relativeLast V (sharpMarkedDefBase V Par) a A)
    (hb : relativeLast V (sharpMarkedDefBase V Par) b B) (ab : a = b ∨ V.mem a b) :
    V.sub A B := by
  obtain ⟨F,hf,ef⟩ := ha
  obtain ⟨G,hg,eg⟩ := hb
  rcases ab with rfl|lt
  · exact (sharp_marked_histories_overlap oa ob hf hg _ _ _ ef eg).symm ▸ fun _ h => h
  · obtain ⟨_,_,rfl,m,r⟩ := hg
    have ea := (m.2 _ ((V.mem_succ _ _).mpr (.inl lt))).2
    have same := sharp_marked_histories_overlap oa ob hf ⟨_,_,rfl,m,r⟩ _ _ _ ef ea
    have h := (sharp_marked_stages_good ob ⟨_,_,rfl,m,r⟩ _ _ eg).2 _ _ lt ea
    exact same.symm ▸ h

theorem sharp_marked_two_members {Par x y : V.obj}
    (hx : sharpLiteralConstructible V Par x) (hy : sharpLiteralConstructible V Par y) :
    ∃ a A, V.Ordinal a ∧ relativeLast V (sharpMarkedDefBase V Par) a A ∧
      V.mem x A ∧ V.mem y A := by
  obtain ⟨a,A,oa,ha,xA⟩ := hx
  obtain ⟨b,B,ob,hb,yB⟩ := hy
  rcases sharp_ordinal_trichotomy oa ob with e|ab|ba
  · exact ⟨b,B,ob,hb,sharp_marked_last_monotone oa ob ha hb (.inl e) _ xA,yB⟩
  · exact ⟨b,B,ob,hb,sharp_marked_last_monotone oa ob ha hb (.inr ab) _ xA,yB⟩
  · exact ⟨a,A,oa,ha,xA,sharp_marked_last_monotone ob oa hb ha (.inr ba) _ yB⟩

theorem sharp_marked_next {Par a A : V.obj} (oa : V.Ordinal a)
    (hA : relativeLast V (sharpMarkedDefBase V Par) a A) :
    ∃ W, relativeLast V (sharpMarkedDefBase V Par) (V.succ a) W ∧ sharpMarkedDefBase V Par A W := by
  obtain ⟨F,hF,eF⟩ := hA
  have oa' := sharp_succ_ordinal oa
  obtain ⟨G,hG⟩ := sharp_actual_marked_history_base V Par (V.succ a) oa'
  obtain ⟨_,_,rfl,mg,rg⟩ := hG
  have gTop := (mg.2 (V.succ a) ((V.mem_succ _ _).mpr (.inr rfl))).2
  have aIn : V.mem a (V.succ a) := (V.mem_succ _ _).mpr (.inr rfl)
  have gPrev := (mg.2 a ((V.mem_succ _ _).mpr (.inl aIn))).2
  have same := sharp_marked_histories_overlap oa oa' hF ⟨_,_,rfl,mg,rg⟩ _ _ _ eF gPrev
  exact ⟨_,⟨G,⟨_,_,rfl,mg,rg⟩,gTop⟩,same.symm ▸ (rg _ _ gTop).1 _ _ aIn rfl gPrev⟩
end IU13B2.Dyadic.InternalTree.Loom
