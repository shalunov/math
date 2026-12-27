import IU11121RowsDensity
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

theorem mono_data (P : Data V j x b c f g) : Mono V b g :=
  fun _ _ ha hd sub => P.mono ha hd sub

theorem plus_data (V : ZFCModel.{0}) : Plus V :=
  fun _ _ _ _ _ _ => add_mono

theorem relative_support (sub : Subproduct R R' p)
    (_sb : V.sub s R.bits) (cb : Controls V R.space B s)
    (co : Relative V R.space p B a) (un : UnionOf V.toSets s R'.bits v) :
    Controls V R.space a v := by
  intro r d hr hd eq
  apply co _ _ hr hd _ (cb _ _ hr hd (fun i y hi => eq _ y ((un i).mpr (.inl hi))))
  have mp := sub.2.2.2.1.1
  have read := sub.2.2.2.2.1
  apply V.map_ext ((R'.product.2.1 _).mp (mp.2 r hr).1)
    ((R'.product.2.1 _).mp (mp.2 d hd).1)
  intro i hi
  have hj := sub.2.2.1 i hi
  have mr := (R.product.2.1 _).mp hr
  have md := (R.product.2.1 _).mp hd
  exact (read _ hr i hi).trans ((map_at mr
    ((eq i _ ((un i).mpr (.inr hi))).mpr (md.2 _ hj).2)).trans (read _ hd i hi).symm)

theorem independent (P : Data V R.bits R.space R.events c f R.ν)
    (sp : Subproduct R R' p) (sb : V.sub s R.bits) (cb : Controls V R.space B s)
    (tb : V.sub t R.bits) (dt : Disjoint V.toSets s t) (db : Disjoint V.toSets R'.bits t) :
    ∃ Z, (∀ a, V.mem a Z ↔ V.mem a R.events ∧ Controls V R.space a t) ∧
      IndependentOrder V R.space R.events R.ν p B Z := by
  obtain ⟨Z,hZ⟩ := V.cut R.events (push R.space (V.env t))
    (fun z => Controls V (z 1) (z 0) (z 2)) (by unfold Controls; sets16410)
  change ∀ a, V.mem a Z ↔ V.mem a R.events ∧ Controls V R.space a t at hZ
  obtain ⟨v,un⟩ := union_set V s R'.bits
  have sd : Disjoint V.toSets v t := fun z m => ((un z).mp m).elim (dt z) (db z)
  have vb : V.sub v R.bits := fun z m => ((un z).mp m).elim (sb z) (sp.2.2.1 z)
  refine ⟨Z,hZ,?_⟩
  intro a ha co d e hd he le
  obtain ⟨md,cd⟩ := (hZ _).mp hd
  obtain ⟨me,ce⟩ := (hZ _).mp he
  have ca := relative_support sp sb cb co un
  obtain ⟨u,cu⟩ := intersection V.laws a d
  obtain ⟨w,cw⟩ := intersection V.laws a e
  apply (compare_iff P.probability ha md me cu cw).mpr
  exact scale_right (support_law P ha md vb tb sd ca cd cu).2
    (support_law P ha me vb tb sd ca ce cw).2 le

theorem supported_cup (P : Data V j x b c f g) (mA : V.Map A V.omega b)
    (ctrl : ∀ i, V.mem i V.omega → Controls V x (V.app A i) t)
    (sub : V.sub u V.omega) (cu : Cup V u A d) : V.mem d b ∧ Controls V x d t := by
  obtain ⟨w,hw,cw⟩ := slice_cup P.alg.2.1 (sub_bound sub) mA sub
  refine ⟨(V.laws.ext w d (fun z => (cw z).trans (cu z).symm)) ▸ hw,?_⟩
  intro r v hr hv eq
  rw [(cup_iff mA sub).mp cu,(cup_iff mA sub).mp cu]
  exact exists_congr fun i => and_congr_right fun hi => ctrl i (sub _ hi) r v hr hv eq

end
end IU11121.Spectra.FreshRows
