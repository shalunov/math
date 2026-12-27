import IU846LawForm

/-! Martin's probability on the given quotient. Determinacy supplies a
tail for each internal event. One binary join realizes the chosen tails
of an arbitrary internal sequence simultaneously. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal IU822Internal.Oracle
open IU842 (allY)
namespace IU846.Laws
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K f A : M}

theorem degreeIn (h : d.Inputs K) (q : DegreeMap d) {y : M} :
    degree y ↔ E y d.Y := by
  constructor
  · rintro ⟨r,ry⟩
    obtain ⟨s,⟨sy,rs⟩,_⟩ := h.quotientMap.2 r ((binary822 h _).mp ry.1)
    exact (ry.unique (zf822 h.zf) (q _ _ rs)).symm ▸ sy
  · intro yy
    obtain ⟨x,xy⟩ := (h.fibers _ yy).1
    exact ⟨x,q _ _ xy⟩

theorem coneTail (h : d.Inputs K) (q : DegreeMap d) (ay : IU841.sub A d.Y) :
    ∃ w, E w d.C ∧ ∀ y, E y d.Y → above y w → (cone d A ↔ E y A) := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf822 h.zf
  obtain ⟨r,br,_⟩ := zf_zeroBinary z (zero822 h.zf)
  obtain ⟨B,_,e⟩ := (zf842 h.zf).relSet d.C d.Y (fun _ y => E y A) (by fm)
  have rowA (y : M) : row B r y ↔ E y A := by
    change app B r y ↔ E y A
    refine (app822 _ _ _).trans ((e _ _).trans ?_)
    exact ⟨fun a => a.2.2,fun a => ⟨(binary822 h _).mp br,ay _ a,a⟩⟩
  have eq : coneRow B r ↔ cone d A := by
    constructor
    · rintro ⟨w,bw,p⟩
      exact ⟨w,(binary822 h _).mp bw,fun y yy yw =>
        (rowA _).mp (p _ ((degreeIn h q).mpr yy) yw)⟩
    rintro ⟨w,wc,p⟩
    exact ⟨w,(binary822 h _).mpr wc,fun y dy yw =>
      (rowA _).mpr (p _ ((degreeIn h q).mp dy) yw)⟩
  obtain ⟨w,hw⟩ := ad_winningCode z (ad822 h.zf h.ad) B br
  exact ⟨w,(binary822 h _).mp hw.binary_code,fun y yy yw =>
    eq.symm.trans ((hw.tail z ((degreeIn h q).mpr yy) yw).symm.trans (rowA y))⟩

theorem upperTape (h : d.Inputs K) (ff : fn d.N (el d.C) f) :
    ∃ u, E u d.C ∧ ∀ i x, ap f i x → turingLe x u := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨u,uc,eu⟩ := Dense.bitTape h (fun p => ∃ i j x,
    ap f i x ∧ pairCode i j p ∧ ap x j d.o) (by lfm)
  refine ⟨u,uc,?_⟩
  intro i x ix
  obtain ⟨ni,xc⟩ := apTyped ff.1 ix
  have col : column u i x := by
    refine ⟨(binary822 h _).mpr uc,(nat822 h.zf _).mpr ni,(binary822 h _).mpr xc,?_⟩
    intro j p pair
    simp only [app822]
    have np := (nat822 h.zf _).mp pair.2.2.1
    have nj := (nat822 h.zf _).mp pair.2.1
    obtain ⟨a,⟨ba,ua⟩,_⟩ := ((h.cantor _).mp uc).2 _ np
    obtain ⟨b,⟨bb,xb⟩,_⟩ := ((h.cantor _).mp xc).2 _ nj
    have e : ap u p d.o ↔ ap x j d.o := by
      refine (eu _ np).trans ⟨?_,fun t => ⟨i,j,x,ix,pair,t⟩⟩
      rintro ⟨k,l,y,ky,pr,yl⟩
      obtain ⟨rfl,rfl⟩ := pairCode.inj (zf822 h.zf) pr pair
      exact apUnique ff ky ix ▸ yl
    have eq : a = b := by
      rcases (bit h.zf _).mp ba with rfl|rfl
      · rcases (bit h.zf _).mp bb with rfl|rfl
        · rfl
        exact apUnique ((h.cantor _).mp uc) ua (e.mpr xb)
      exact apUnique ((h.cantor _).mp xc) (e.mp ua) xb
    subst b
    exact fun v => ⟨fun t => apUnique ((h.cantor _).mp uc) ua t ▸ xb,
      fun t => apUnique ((h.cantor _).mp xc) xb t ▸ ua⟩
  exact col.turingLe (zf822 h.zf)

theorem martinProbability (s : Setting d) (q : DegreeMap d) : ∃ p, MartinLaw d p := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨K,h⟩ := s.inputs
  apply indicator s (coneForm d)
  intro f ff
  let R (i w : M) := ∀ A, ap f i A → ∀ y, E y d.Y → above y w → (cone d A ↔ E y A)
  have ht : ∀ i, d.N i → ∃ w, E w d.C ∧ R i w := by
    intro i ni
    obtain ⟨A,⟨ay,ia⟩,_⟩ := ff.2 i ni
    obtain ⟨w,wc,t⟩ := coneTail h q ay
    exact ⟨w,wc,fun B ib => apUnique ff ia ib ▸ t⟩
  obtain ⟨g,fg,eg⟩ := realChoice h (R := R) (by lfm) ht
  obtain ⟨u,uc,e⟩ := upperTape h fg
  obtain ⟨y,⟨yy,uy⟩,_⟩ := h.quotientMap.2 _ uc
  refine ⟨y,yy,?_⟩
  intro i A ia
  obtain ⟨w,⟨_,iw⟩,_⟩ := fg.2 i (apTyped ff.1 ia).1
  exact eg i w iw _ ia _ yy (((q _ _ uy).above_iff w).mpr (e i w iw))

end IU846.Laws
