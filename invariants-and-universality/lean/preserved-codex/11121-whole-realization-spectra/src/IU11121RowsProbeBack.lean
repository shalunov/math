import IU11121RowsProbeNull
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem last_axis (sig : Sigma V.toSets i b) (prod : Product V.toSets i b i b p d) :
    ∃ f, Meas V.toSets p d i b f ∧ ∀ x y, V.mem x i → V.mem y i →
      V.app f (V.ordered x y) = y := by
  obtain ⟨r,hr⟩ := V.relate p i (V.env i) (fun z => ∃ x, z 0 = V.ordered x (z 1))
    (by sets16410)
  obtain ⟨f,mf,rf⟩ := select hr (by
    intro z mz
    obtain ⟨x,y,_,my,rfl⟩ := (prod.1 _).mp mz
    exact ⟨_,my,x,rfl⟩)
  have h (x y) (mx : V.mem x i) (my : V.mem y i) : V.app f (V.ordered x y) = y := by
    obtain ⟨_,k⟩ := rf _ ((prod_mem prod.1).mpr ⟨mx,my⟩)
    exact (ordered_inj (M:=V) k).2.symm
  refine ⟨f,⟨mf,?_⟩,h⟩
  intro a ma
  obtain ⟨w,hw⟩ := V.cartesian i a
  refine ⟨_,prod.2.2.1 w ⟨_,_,sig.2.1,ma,hw⟩,?_⟩
  intro z
  constructor
  · intro m
    obtain ⟨x,y,mx,my,rfl⟩ := (hw _).mp m
    have yi := event_subset sig ma _ my
    exact ⟨(prod_mem prod.1).mpr ⟨mx,yi⟩,by rw [h _ _ mx yi];exact my⟩
  rintro ⟨m,k⟩
  obtain ⟨x,y,mx,my,rfl⟩ := (prod.1 _).mp m
  rw [h _ _ mx my] at k
  exact (prod_mem hw).mpr ⟨mx,k⟩

theorem probe_consistent (lb : Leb V.toSets i b μ) (prod : Product V.toSets i b i b p d)
    (mf : Meas V.toSets p d i b f) :
    ∃ a, V.mem a d ∧ ∀ x y, V.mem x i → V.mem y i →
      (V.atPair a x y ↔ V.app f (V.ordered x y) = y) := by
  obtain ⟨s,hs⟩ := V.relate i i (V.env i) (fun v => v 0 = v 1) (by sets16410)
  obtain ⟨g,mg,rg⟩ := select hs (fun x mx => ⟨x,mx,rfl⟩)
  have eg (x) (mx : V.mem x i) : V.app g x = x := (show x = V.app g x from rg x mx).symm
  have sm := lb.2.1.1
  have mh : Meas V.toSets i b i b g := by
    refine ⟨mg,fun a ma => ⟨a,ma,fun x => ?_⟩⟩
    constructor
    · intro m
      have mx := event_subset sm ma x m
      exact ⟨mx,by rw [eg _ mx];exact m⟩
    rintro ⟨mx,m⟩
    rwa [eg _ mx] at m
  obtain ⟨B,mB,read⟩ := borel_graph lb.1 (interval_standard lb) prod mh
  obtain ⟨l,ml,el⟩ := last_axis sm prod
  obtain ⟨k,mk,ek⟩ := pair_map_meas prod.2.1 prod mf ml
  obtain ⟨a,ma,pa⟩ := mk.2 _ mB
  refine ⟨a,ma,?_⟩
  intro x y mx my
  have m := (prod_mem prod.1).mpr ⟨mx,my⟩
  have mi := (mf.1.2 _ m).1
  change V.mem (V.ordered x y) a ↔ _
  rw [pa,and_iff_right m,ek _ m,el _ _ mx my]
  exact (read _ _ mi my).trans (by rw [eg _ mi])

theorem trace_preimage (law : Law V i b μ p d ρ) (test : PlaneGN V i b μ p d ρ)
    (joint : SampleJoint V i b p d ρ ν T h) (tr : NullTraces V i b μ i b A) :
    ∃ N, V.mem N d ∧ V.app ρ N = V.empty ∧ ∀ z, V.mem z p → V.mem (V.app h z) A → V.mem z N := by
  obtain ⟨B,hB⟩ := V.cut p (push h (V.env A))
    (fun s => ∃ y, V.atPair (s 1) (s 0) y ∧ V.mem y (s 2)) (by sets16410)
  have eq (z) : V.mem z B ↔ V.mem z p ∧ V.mem (V.app h z) A := by
    refine (hB _).trans (and_congr_right fun m => ?_)
    exact ⟨fun ⟨y,k,l⟩ => by change V.atPair h z y at k;rw [map_at joint.2.1.1 k];exact l,
      fun k => ⟨_,(joint.2.1.1.2 _ m).2,k⟩⟩
  obtain ⟨N,mN,zN,hN⟩ := test B (fun _ m => ((eq _).mp m).1) (by
    intro g mg
    obtain ⟨G,pg⟩ := graph_point law.2.1.1 mg.1
    obtain ⟨l,ml,el⟩ := measurable_follow (graph_observation law.1.2.1.1 law.2.1 mg pg) joint.1
    obtain ⟨w,mw,zw,no⟩ := tr _ ml
    refine ⟨w,mw,zw,?_⟩
    intro x mx n k
    have hit := ((eq _).mp k).2
    rw [joint.2.2.1 _ _ mx (mg.1.2 _ mx).1] at hit
    apply no _ mx n
    rw [el _ mx,pg.2 _ mx]
    exact hit)
  exact ⟨_,mN,zN,fun _ m k => hN _ ((eq _).mpr ⟨m,k⟩)⟩

end
end IU11121.Spectra.FreshRows
