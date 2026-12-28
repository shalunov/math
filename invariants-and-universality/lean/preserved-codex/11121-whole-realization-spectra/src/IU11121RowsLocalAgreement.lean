import IU11121RowsInverseLaw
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


def LocalAgreement (V : ZFCModel.{0}) (i b μ y c : V.obj) :=
  ∀ f, V.Map f i y → ∀ r, V.mem r b → V.app μ r ≠ V.empty →
    ∃ h, Meas V.toSets i b y c h ∧ ∀ a, V.mem a b → V.app μ a = V.empty →
      ∃ x, V.mem x r ∧ ¬ V.mem x a ∧ V.app h x = V.app f x

theorem local_interval (lb : Leb V.toSets i b μ) (na : Atomless V.toSets i μ)
    (ag : BorelAgreement V i b μ) : LocalAgreement V i b μ i b := by
  intro f mf r mr pos
  obtain ⟨ν,cond⟩ := condition_probability lb.2.1 mr pos
  have nν := conditioned_atomless lb.1 lb.2.1 na cond
  obtain ⟨g,k,tr,mk,left⟩ := inverse_law lb cond.1 nν
  obtain ⟨_,ma,eq⟩ := IU11122.compose_internal tr.1.1 mf
  obtain ⟨l,E,ml,hit,nn⟩ := ag _ ma
  obtain ⟨h,mh,read⟩ := measurable_follow mk ml
  refine ⟨_,mh,?_⟩
  intro a ma' zero
  have p := lb.2.1
  obtain ⟨s,ds⟩ := difference V.laws r a
  obtain ⟨u,du⟩ := difference V.laws i s
  have mu := p.1.2.2.1 _ _ _ p.1.2.1 (p.1.2.2.1 _ _ _ mr ma' ds) du
  obtain ⟨t,mt,ct⟩ := cap_meas p.1 mu mr
  have ta : V.sub t a := by
    intro x m
    obtain ⟨xu,xr⟩ := (ct _).mp m
    exact Classical.byContradiction fun no => ((du _).mp xu).2 ((ds _).mpr ⟨xr,no⟩)
  have zu : V.app ν u = V.empty := by
    apply (cond.2 _ _ mu ct).2.mpr
    have sub := IU11122.measure_mono p mt ma' ta
    rw [zero] at sub
    exact empty_bound (V := V) sub
  obtain ⟨w,mw,pre,zw⟩ := tr.2 _ mu
  by_contra bad
  refine nn ⟨_,mw,zw.trans zu,?_⟩
  intro x mx
  obtain ⟨xi,e⟩ := (hit _).mp mx
  have yi := (tr.1.1.2 _ xi).1
  refine (pre _).mpr ⟨xi,(du _).mpr ⟨yi,?_⟩⟩
  intro m
  obtain ⟨yr,no⟩ := (ds _).mp m
  exact bad ⟨_,yr,no,by rw [read _ yi,left _ xi,← e,eq _ xi]⟩

theorem local_retract (localI : LocalAgreement V i b μ i b)
    (encode : V.Map g y i) (decode : Meas V.toSets i b y c h)
    (left : ∀ z, V.mem z y → V.app h (V.app g z) = z)
    (sig : Sigma V.toSets i b) : LocalAgreement V i b μ y c := by
  intro f mf r mr pos
  obtain ⟨_,mk,read⟩ := IU11122.compose_internal mf encode
  obtain ⟨l,ml,ev⟩ := localI _ mk r mr pos
  obtain ⟨t,mt,et⟩ := measurable_follow ml decode
  refine ⟨_,mt,?_⟩
  intro a ma za
  obtain ⟨x,mx,no,eq⟩ := ev _ ma za
  have xi := event_subset sig mr _ mx
  exact ⟨_,mx,no,by rw [et _ xi,eq,read _ xi,left _ (mf.2 _ xi).1]⟩

theorem local_standard (lb : Leb V.toSets i b μ) (na : Atomless V.toSets i μ)
    (agree : IU11122.RealAgreement V) (std : Standard V.toSets i b y c) :
    LocalAgreement V i b μ y c := by
  obtain ⟨g,h,mg,mh,left⟩ := standard_retract lb.1 std
  exact local_retract (local_interval lb na (interval_agreement lb agree)) mg.1 mh left lb.2.1.1

end
end IU11121.Spectra.FreshRows
