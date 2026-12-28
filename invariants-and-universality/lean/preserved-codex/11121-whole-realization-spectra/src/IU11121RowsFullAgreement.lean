import IU11121RowsGlue
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem adh_union (pr : Probability V.toSets i b μ) (mf : V.Map f i y)
    (mp : V.Map p V.omega b) (un : UnionSeq V.toSets p a)
    (ok : ∀ n, V.mem n V.omega → ∃ h, Part V i b μ y c f h (V.app p n)) :
    ∃ h, Part V i b μ y c f h a := by
  obtain ⟨w,pc,sub⟩ := disjointify pr.1 mp un
  obtain ⟨K,hK⟩ := V.cartesian i y
  obtain ⟨R,hR⟩ := V.relate V.omega (V.power K)
    (push p (push i (push b (push μ (push y (push c (push f (V.env V.empty))))))))
    (fun s => ∃ e, V.atPair (s 2) (s 0) e ∧
      PartRaw V (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 1) e (s 9))
    (by apply D.some;apply D.both (D.atPair V 6 1 0);exact dPartRaw V 7 8 9 10 11 12 2 0 13)
  obtain ⟨g,mg,ev⟩ := select hR (by
    intro n mn
    obtain ⟨h,hh⟩ := ok _ mn
    refine ⟨h,(V.laws.power_spec _ _).mpr ?_,_,(mp.2 _ mn).2,(part_iff pr mf).mpr hh⟩
    intro z m
    obtain ⟨x,mx,e⟩ := hh.1.1.1 _ m
    exact (hK _).mpr ⟨_,_,mx,(hh.1.1.2 _ mx).1,e⟩)
  have parts (n) (mn : V.mem n V.omega) : Part V i b μ y c f (V.app g n) (V.app p n) := by
    obtain ⟨e,h,r⟩ := ev n mn
    rw [map_at mp (show V.atPair p n e from h)]
    exact (part_iff pr mf).mp r
  obtain ⟨h,mh,read⟩ := glue_map pr.1 pc mg (fun _ m => (parts _ m).1)
  refine ⟨h,mh,?_⟩
  intro e me ea no
  apply null_pieces pr me pc.1 (fun x m => (pc.2.1 _).mp (ea _ m))
  intro n t mn ct
  have mt := cap_event V.laws pr.1 me (pc.1.2 _ mn).1 ct
  refine (parts _ mn).2 _ mt (fun _ m => sub _ mn _ ((ct _).mp m).2) ?_
  intro x mx
  obtain ⟨xe,hit⟩ := (ct _).mp mx
  rw [← read _ _ mn hit]
  exact no _ xe

theorem probability_full (pr : Probability V.toSets i b μ) : V.app μ i ≠ V.empty :=
  weight_pos N.one_pos N.one_pos pr.2.2.2.2.1

theorem full_agreement (pr : Probability V.toSets i b μ) (mf : V.Map f i y)
    (localA : LocalAgreement V i b μ y c) : ∃ h, Part V i b μ y c f h i := by
  obtain ⟨D,hD⟩ := V.cut b
    (push i (push b (push μ (push y (push c (push f (V.env V.empty)))))))
    (fun s => ∃ h, PartRaw V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) h (s 0) (s 7))
    (by apply D.some;exact dPartRaw V 2 3 4 5 6 7 0 1 8)
  have read (e) : V.mem e D ↔ V.mem e b ∧ ∃ h, Part V i b μ y c f h e :=
    (hD _).trans (and_congr Iff.rfl (exists_congr fun _ => part_iff pr mf))
  have sub : V.sub D b := fun _ m => ((read _).mp m).1
  have cl : UnionClosed V b D := by
    refine ⟨sub,?_,?_⟩
    · obtain ⟨h,mh,_⟩ := localA _ mf i pr.1.2.1 (probability_full pr)
      exact (read _).mpr ⟨sigma_empty pr.1,h,mh,fun t _ sm _ =>
        by rw [empty_bound (V := V) sm,pr.2.2.2.1]⟩
    intro p a mp un
    have mb := codomain mp sub
    exact (read _).mpr ⟨pr.1.2.2.2 _ _ mb un,
      adh_union pr mf mb un (fun _ m => ((read _).mp (mp.2 _ m).1).2)⟩
  obtain ⟨r,mr,top⟩ := maximal_event pr cl
  obtain ⟨mb,h,mh,adh⟩ := (read _).mp mr
  obtain ⟨t,dt⟩ := difference V.laws i r
  have mt := pr.1.2.2.1 _ _ _ pr.1.2.1 mb dt
  have zt : V.app μ t = V.empty := by
    by_contra pos
    obtain ⟨g,e,part,me,et,ne⟩ := adherent_piece pr mf localA mt pos
    exact ne (maximal_off pr cl mr top ((read _).mpr ⟨me,_,part⟩)
      (fun _ m => ((dt _).mp (et _ m)).2))
  refine ⟨h,mh,?_⟩
  intro a ma _ no
  apply split_null V.laws pr ma mt zt
  intro u mu du
  refine adh u mu ?_ (fun _ m => no _ ((du _).mp m).1)
  intro x mx
  obtain ⟨xa,off⟩ := (du _).mp mx
  exact Classical.byContradiction fun n => off ((dt _).mpr ⟨event_subset pr.1 ma _ xa,n⟩)

end
end IU11121.Spectra.FreshRows
