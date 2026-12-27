import IU11121MiddlePatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

def SmallTrace (V : ZFCModel.{0}) (i f a : V.obj) :=
  ∃ h, V.sub h i ∧ V.AtMost h V.omega ∧
    ∀ z, V.mem z i → V.atPair a z (V.app f z) → V.mem z h

def SmallPositive (V : ZFCModel.{0}) (i y Q a : V.obj) :=
  ∃ h, V.sub h i ∧ V.AtMost h V.omega ∧
    ∀ z, V.mem z i → ¬ VerticalNull V.toSets y Q a z → V.mem z h

/-- A countable trace can be deleted before applying the hit test.
In the other direction the countably many positive sections are added
to the exceptional hits on null sections. -/
theorem trace_ideal (lb : Leb V.toSets i b l) (na : Atomless V.toSets i l)
    (ms : V.Map s i i) (sy : Sigma V.toSets y c) (pr : Product V.toSets i b y c p d)
    (sam : Sampler V.toSets i b l y c Q w e t) (hit : SectionHits V i l e s)
    (rf : Read V.toSets i y s t f) (ha : V.mem a d) :
    SmallTrace V i f a ↔ SmallPositive V i y Q a := by
  obtain ⟨v,g,h,hv,_,_,read,ss,_,_⟩ := sampler_events lb.1.2.1 sy pr sam ha
  have atx (x) (hx : V.mem x i) :
      V.atPair v x (V.app s x) ↔ V.atPair a x (V.app f x) := by
    rw [rf.2 _ hx]
    exact read _ _ hx (ms.2 _ hx).1
  have eq (x) (hx : V.mem x i) : VerticalNull V.toSets y Q a x ↔ NullSection V i l v x := by
    obtain ⟨sg,sh,law⟩ := ss _ hx
    constructor
    · rintro ⟨z,m,n⟩
      exact ⟨_,sh,law.trans ((congrArg _ (section_eq sg m)).trans n)⟩
    rintro ⟨z,m,n⟩
    exact ⟨_,sg,law.symm.trans ((congrArg _ (section_eq sh m)).trans n)⟩
  constructor
  · rintro ⟨z,zi,zm,cover⟩
    have mz := (countable_null lb.1 lb.2.1 na zi zm).1
    obtain ⟨patch,pp⟩ := V.cartesian z i
    have mp := sam.1.2.2.1 _ ⟨z,i,mz,lb.1.2.1.2.1,pp⟩
    obtain ⟨r,dr⟩ := difference V.laws v patch
    have mr := sam.1.2.1.2.2.1 _ _ _ hv mp dr
    have misses : ¬ Hit V.toSets i s r := by
      rintro ⟨x,hx,m⟩
      obtain ⟨inV,no⟩ := (dr _).mp m
      exact no ((prod_mem pp).mpr ⟨cover x hx ((atx _ hx).mp inV),(ms.2 _ hx).1⟩)
    obtain ⟨q,qi,qm,all⟩ := Classical.byContradiction (fun n => misses ((hit _ mr).1 n))
    obtain ⟨u,ui,um,zu,qu⟩ := Extension.double_bound (V := V) ⟨V.omega_card,.inl rfl⟩ zi qi zm qm
    refine ⟨u,ui,um,?_⟩
    intro x hx high
    by_cases m : V.mem x z
    · exact zu x m
    apply qu
    apply all _ hx
    rintro ⟨d,sd,nil⟩
    apply high
    apply (eq _ hx).mpr
    refine ⟨d,?_,nil⟩
    intro w
    rw [sd,dr,prod_mem pp]
    tauto
  rintro ⟨z,zi,zm,cover⟩
  obtain ⟨q,qi,qm,all⟩ := (hit v hv).2
  obtain ⟨u,ui,um,zu,qu⟩ := Extension.double_bound (V := V) ⟨V.omega_card,.inl rfl⟩ zi qi zm qm
  refine ⟨u,ui,um,?_⟩
  intro x hx m
  by_cases pos : VerticalNull V.toSets y Q a x
  · exact qu _ (all x hx ((eq _ hx).mp pos) ((atx _ hx).mpr m))
  exact zu _ (cover _ hx pos)

theorem all_marginals (lb : Leb V.toSets i b l) (na : Atomless V.toSets i l)
    (ms : V.Map s i i) (sy : Sigma V.toSets y c) (pr : Product V.toSets i b y c p d)
    (sam : Sampler V.toSets i b l y c Q w e t) (hit : SectionHits V i l e s) :
    ∃ f, Read V.toSets i y s t f ∧
      (∀ a, V.mem a d → (SmallTrace V i f a ↔ SmallPositive V i y Q a)) ∧
      ∀ μ, Probability V.toSets i b μ → Atomless V.toSets i μ →
        GraphTests V.toSets i b y d μ Q f ∧ Realizes V.toSets i b y p d μ Q f := by
  obtain ⟨f,rf,r⟩ := simultaneous_read lb.1 ms sy pr sam hit
  exact ⟨f,rf,fun _ => trace_ideal lb na ms sy pr sam hit rf,r⟩

end
end IU11121.Spectra
