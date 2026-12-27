import IU11121SeedPatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

/-- Exact middle-row sufficiency reduction for the internal sampler and
the partial graph. The extension-wide PairGeometry assertion is a separate
obligation, not a consequence of tests on old plane events. -/
theorem middle_patch (lb : Leb V.toSets i b l) (na : Atomless V.toSets i l)
    (pg : PartialGraph V k i X Y s r) (geom : PairGeometry V i b l e k X Y)
    (std : Standard V.toSets i b y c) (ker : Kernel V.toSets i b y c Q)
    (sam : Sampler V.toSets i b l y c Q w e t) (pr : Product V.toSets i b y c p d)
    (atoms : AE V.toSets i b l (fun z => HasAtom V.toSets y (V.app Q z))) :
    ∃ g, (∀ n, V.mem n k → V.app g (V.app X n) =
      V.app t (V.ordered (V.app X n) (V.app Y n))) ∧
      (∀ z, V.mem z i → ¬ V.mem z s → HasAtom V.toSets y (V.app Q z) →
        V.app (V.app Q z) (V.singleton (V.app g z)) ≠ V.empty) ∧
      GraphTests V.toSets i b y d l Q g ∧ Realizes V.toSets i b y p d l Q g := by
  obtain ⟨f,mf,hf⟩ := select_atom lb.1 std ker
  obtain ⟨mx,_,my,_,ms,im,mr,_,rr⟩ := id pg
  obtain ⟨g,mg,tr,off⟩ := patch_map ms mr sam mf
  have base (z) (hz : V.mem z i) (n : ¬ V.mem z s) (a : HasAtom V.toSets y (V.app Q z)) :
      V.app (V.app Q z) (V.singleton (V.app g z)) ≠ V.empty := by
    rw [off _ hz n]
    exact hf z hz a
  have along (n) (hn : V.mem n k) : V.app g (V.app X n) =
      V.app t (V.ordered (V.app X n) (V.app Y n)) := by
    rw [tr _ ((im _).mpr ⟨n,hn,rfl⟩),rr _ hn]
  have tests : GraphTests V.toSets i b y d l Q g := by
    refine ⟨?_,fun _ ha => patch_null lb na pg geom std ker sam pr atoms mg base tr ha⟩
    intro a ha pos
    obtain ⟨v,_,_,hv,_,_,read,_,sec,_⟩ := sampler_events lb.1.2.1 std.2.1 pr sam ha
    obtain ⟨n,hn,hit⟩ := (geom _ hv).1 (mt (sec _).mpr pos)
    refine ⟨_,(mx.2 _ hn).1,?_⟩
    rw [along _ hn]
    exact (read _ _ (mx.2 _ hn).1 (my.2 _ hn).1).mp hit
  exact ⟨g,along,base,tests,internal_two_tests V.laws std.2.1 pr mg tests⟩

/-- The third-model scheduling consequences used for a single kernel
pullback. Countability refers to the model's own omega. -/
def SectionHits (V : ZFCModel.{0}) (i l e s : V.obj) :=
  ∀ a, V.mem a e →
    (¬ (∃ h, V.sub h i ∧ V.AtMost h V.omega ∧
      ∀ x, V.mem x i → ¬ NullSection V i l a x → V.mem x h) → Hit V.toSets i s a) ∧
    ∃ h, V.sub h i ∧ V.AtMost h V.omega ∧ ∀ x, V.mem x i → NullSection V i l a x →
      V.atPair a x (V.app s x) → V.mem x h

theorem seed_trace (bi : BorelI V.toSets i b) (hit : SectionHits V i l e s)
    (pr : Probability V.toSets i b μ) (na : Atomless V.toSets i μ) :
    SeedTests V i b l e μ s := by
  intro a ha
  obtain ⟨pos,h,si,sm,tr⟩ := hit a ha
  constructor
  · intro high
    apply pos
    rintro ⟨w,wi,wm,cov⟩
    obtain ⟨mw,zw⟩ := countable_null bi pr na wi wm
    exact high ⟨w,mw,zw,fun x hx nx => Classical.byContradiction fun k => nx (cov x hx k)⟩
  rintro ⟨w,mw,zw,sec⟩
  obtain ⟨mh,zh⟩ := countable_null bi pr na si sm
  obtain ⟨u,un⟩ := union_set V w h
  obtain ⟨mu,zu⟩ := null_cup pr mw mh zw zh un
  refine ⟨u,mu,zu,?_⟩
  intro x hx no m
  have n := fun t => no ((un _).mpr t)
  exact n (.inr (tr x hx (sec _ hx (fun k => n (.inl k))) m))

theorem simultaneous_read (bi : BorelI V.toSets i b) (ms : V.Map s i i)
    (sy : Sigma V.toSets y c) (pr : Product V.toSets i b y c p d)
    (sam : Sampler V.toSets i b l y c Q w e t) (hit : SectionHits V i l e s) :
    ∃ f, Read V.toSets i y s t f ∧ ∀ μ, Probability V.toSets i b μ →
      Atomless V.toSets i μ → GraphTests V.toSets i b y d μ Q f ∧
        Realizes V.toSets i b y p d μ Q f := by
  obtain ⟨f,rf,all⟩ := sampler_realization bi.2.1 sy pr sam ms
  exact ⟨f,rf,fun μ prob na => all μ (seed_trace bi hit prob na)⟩

end
end IU11121.Spectra
