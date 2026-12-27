import IU11121RealTests
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

theorem generated_read {H : V.obj → Prop} (sig : Sigma V.toSets x b)
    (gen : Generated V.toSets y c H) (mf : V.Map f x y)
    (base : ∀ a, H a → Readable V x b f a) : Meas V.toSets x b y c f := by
  obtain ⟨U,hU⟩ := V.cut c (push b (push x (V.env f)))
    (fun z => ∃ a, V.mem a (z 1) ∧ Pull V (z 2) (z 3) (z 0) a) (by unfold Pull; sets16410)
  have code (a) : V.mem a U ↔ V.mem a c ∧ Readable V x b f a :=
    (hU a).trans (and_congr_right fun _ => exists_congr fun _ =>
      and_congr_right fun _ => pull_iff (V := V) mf)
  have high : Readable V x b f y :=
    ⟨x,sig.2.1,fun z => ⟨fun m => ⟨m,(mf.2 _ m).1⟩,And.left⟩⟩
  have sub := gen.2.2 U (read_sigma sig gen.1 mf high code)
    (fun a ha => (code _).mpr ⟨gen.2.1 _ ha,base _ ha⟩)
  exact ⟨mf,fun a ha => ((code a).mp (sub _ ha)).2⟩

theorem slice_map (sy : Sigma V.toSets y c)
    (prod : Product V.toSets i b y c p d) (hx : V.mem x i) :
    ∃ f, Meas V.toSets y c p d f ∧ ∀ z, V.mem z y → V.app f z = V.ordered x z := by
  obtain ⟨A,hA⟩ := V.relate y p (V.env x) (fun s => s 1 = V.ordered (s 2) (s 0)) (by sets16410)
  obtain ⟨f,mf,ev⟩ := select hA (fun z hz => ⟨_,(prod.1 _).mpr ⟨x,z,hx,hz,rfl⟩,rfl⟩)
  have val (z) (hz : V.mem z y) : V.app f z = V.ordered x z := ev z hz
  refine ⟨f,generated_read sy prod.2 mf ?_,val⟩
  rintro a ⟨s,t,_,ht,pr⟩
  by_cases h : V.mem x s
  · refine ⟨t,ht,fun z => ?_⟩
    have sub := (V.laws.power_spec y t).mp (sy.1 _ ht)
    by_cases k : V.mem z y
    · rw [val _ k,prod_mem pr]; tauto
    exact iff_of_false (fun m => k (sub _ m)) (fun m => k m.1)
  have emp : Diff V.toSets y y V.empty :=
    fun z => iff_of_false (V.laws.empty_spec _) (fun q => q.2 q.1)
  refine ⟨_,sy.2.2.1 _ _ _ sy.2.1 sy.2.1 emp,fun z => iff_of_false (V.laws.empty_spec _) ?_⟩
  rintro ⟨zy,m⟩
  rw [val _ zy,prod_mem pr] at m
  exact h m.1

theorem sections (sy : Sigma V.toSets y c) (prod : Product V.toSets i b y c p d)
    (ha : V.mem a d) :
    ∃ f, V.Map f i c ∧ ∀ x, V.mem x i → SectionAt V.toSets y a x (V.app f x) := by
  obtain ⟨A,hA⟩ := V.relate i c (push y (V.env a))
    (fun z => SectionAt V.toSets (z 2) (z 3) (z 0) (z 1)) (by unfold SectionAt; sets16410)
  apply select hA
  intro x hx
  obtain ⟨f,mf,ev⟩ := slice_map sy prod hx
  obtain ⟨s,hs,pr⟩ := mf.2 _ ha
  exact ⟨s,hs,fun z => (pr z).trans (and_congr_right fun h => by
    change V.mem (V.app f z) a ↔ V.mem (V.ordered x z) a
    rw [ev _ h])⟩

end
end IU11121.Spectra
