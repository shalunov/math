import IU11121RecursiveSigma
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

theorem Plans.axis {left : Bool} (pl : Plans V i p D r)
    (bi : BorelI V.toSets i b) (pr : ProdSet V.toSets i i p)
    (ax : AxisValue V i p f left) : Meas V.toSets p D i b f := by
  refine generated_read pl.sigma bi.2 ax.1 ?_
  rintro a ⟨t,ht,ray⟩
  obtain ⟨o,_,inside⟩ := bi.1
  obtain ⟨u,hu⟩ := V.cut p (push f (V.env a))
    (fun z => ∃ x, V.atPair (z 1) (z 0) x ∧ V.mem x (z 2)) (by sets16410)
  have pre : Pre V.toSets p f a u := by
    intro z
    refine (hu _).trans (and_congr_right fun m =>
      ⟨fun ⟨_,e,h⟩ => (map_at ax.1 e).symm ▸ h,fun h => ⟨_,(ax.1.2 _ m).2,h⟩⟩)
  obtain ⟨e,de⟩ := difference V.laws p u
  have l : Leaf V i e t left := by
    intro x y hx hy
    have h := (prod_mem pr).mpr ⟨hx,hy⟩
    have hi := (ax.1.2 _ h).1
    unfold Sets.atPair
    rw [de,pre,ray,and_iff_right h,and_iff_right h,and_iff_right hi,
      cut_strict ((inside _).mp hi).1 ((inside _).mp ht).1,ax.2 _ _ hx hy]
    rfl
  have nil : V.AtMost V.empty V.omega := sub_bound (fun _ h => (V.laws.empty_spec _ h).elim)
  have he := pl.2.2.2.1 e _ (fun _ m => ((de _).mp m).1) nil
    (fun _ h => (V.laws.empty_spec _ h).elim) (.inr ⟨V.laws.empty_spec,_,ht,by
      cases left
      · exact .inr l
      exact .inl l⟩)
  refine ⟨u,pl.neg he (fun z => ?_),pre⟩
  rw [de,pre]
  tauto

theorem Plans.covers (pl : Plans V i p D r)
    (bi : BorelI V.toSets i b) (prod : Product V.toSets i b i b p d) : V.sub d D := by
  obtain ⟨f,mf,x⟩ := first_map bi.2.1 prod
  obtain ⟨g,ag⟩ := second_map prod.1
  have af : AxisValue V i p f true := ⟨mf.1,x⟩
  obtain ⟨h,mh,v⟩ := pair_map_meas pl.sigma prod
    (pl.axis bi prod.1 af) (pl.axis bi prod.1 ag)
  intro a ma
  obtain ⟨s,ms,pre⟩ := mh.2 _ ma
  have sub := (V.laws.power_spec _ _).mp (prod.2.1.1 _ ma)
  have eq : s = a := by
    apply V.laws.ext
    intro z
    rw [pre]
    have fix (hz : V.mem z p) : V.app h z = z := by
      rw [v z hz]
      obtain ⟨a,b,ha,hb,rfl⟩ := (prod.1 _).mp hz
      rw [x _ _ ha hb,ag.2 _ _ ha hb]
      rfl
    exact ⟨fun ⟨m,l⟩ => fix m ▸ l,fun m => ⟨sub _ m,(fix (sub _ m)).symm ▸ m⟩⟩
  exact eq ▸ ms

end
end IU11121.Spectra.Recursive
