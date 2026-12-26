import IU4102AddressEvaluationBank
import IU4102RawQuotient
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def RosterLabelSet (C E i f U : V) : Prop :=
  ∀ y, y ∈ U ↔ ∃ k x, val f k x ∧ RankRead C E i x y

def rosterLabelSetF (C E i f U : Nat) : F :=
  .all (iffF (.mem 0 (U+1)) (ex (ex (both (valF (f+3) 1 0)
    (rankReadF (C+3) (E+3) (i+3) 0 2)))))

theorem rosterLabelSetS (s : Nat → V) (C E i f U : Nat) :
    sat (rosterLabelSetF C E i f U) s ↔ RosterLabelSet (s C) (s E) (s i) (s f) (s U) := by
  simp only [rosterLabelSetF,RosterLabelSet,sat,iffS,exS,andS,valS,rankReadS,push]

theorem rosterLabelSetExists (H : ZF V) {w C E i f : V}
    (h : RankedRoster w C i f) (dc : internal (row C i)) :
    ∃ U, ∀ Z, RosterLabelSet C E i f Z ↔ Z = U := by
  obtain ⟨r,_,er⟩ := makeGraph (A := el w) (B := fun _ => True)
    H ⟨w,fun _ => Iff.rfl⟩ (fun k y => ∃ x, val f k x ∧ RankRead C E i x y)
    (ex (both (pairF 1 2 0) (ex (both (valF 7 3 0) (rankReadF 4 5 6 0 1)))))
    (push C (push E (push i fun _ => f)))
    (by intros; simp only [exS,andS,pairS,valS,rankReadS,push])
    (fun _ _ _ _ => trivial) (by
      intro k kw
      obtain ⟨x,kx⟩ := total h kw
      obtain ⟨y,ey⟩ := rankReadExists H dc (typed h kx).2
      refine ⟨y,fun z => ⟨?_,fun e => ⟨x,kx,(ey z).mpr e⟩⟩⟩
      rintro ⟨x',kx',rx⟩
      exact (ey z).mp ((unique h kx' kx) ▸ rx))
  obtain ⟨U,eU⟩ := rangeSetExists H r
  have eu : RosterLabelSet C E i f U := by
    intro y
    exact (((eU U).mpr rfl) y).trans ⟨fun ⟨k,ky⟩ => ⟨k,((er k y).mp ky).2⟩,
      fun ⟨k,x,kx,xy⟩ => ⟨k,(er k y).mpr ⟨(typed h kx).1,x,kx,xy⟩⟩⟩
  exact ⟨U,fun z => ⟨fun h' => ext H fun y => (h' y).trans (eu y).symm,
    fun e => e.symm ▸ eu⟩⟩

theorem rosterLabelSetReflect (H : ZF V) {w a L C E Q i f g U T : V}
    (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : le i a) (hg : RankedRoster w C i g) (hf : RankedRoster w C i f)
    (u : RosterLabelSet C E i f U) (v : RosterLabelSet C E i g T) :
    U = T ↔ hit E i f g ∧ hit E i g f := by
  have matchOne {f' g' X Y : V} (h' : RankedRoster w C i f')
      (x' : RosterLabelSet C E i f' X) (y' : RosterLabelSet C E i g' Y) :
      sub X Y ↔ hit E i f' g' := by
    constructor
    · intro h k x kx
      obtain ⟨z,ez⟩ := rankReadExists H (rowSet tw.1 ia) (typed h' kx).2
      have xz := (ez z).mpr rfl
      obtain ⟨n,r,nr,rz⟩ := (y' z).mp (h z ((x' z).mpr ⟨k,x,kx,xz⟩))
      exact ⟨n,r,nr,(rankReadReflect H tw ia lad ha xz rz).mp rfl⟩
    · intro h z hz
      obtain ⟨k,x,kx,xz⟩ := (x' z).mp hz
      obtain ⟨n,r,nr,xr⟩ := h k x kx
      have rC := (towerEquiv H tw lad ha ia).2.1 x r xr
      obtain ⟨y,ey⟩ := rankReadExists H (rowSet tw.1 ia) ((relSame H tw ia).mp rC).1
      have ry := (ey y).mpr rfl
      have zy := (rankReadReflect H tw ia lad ha xz ry).mpr xr
      exact (y' z).mpr ⟨n,r,nr,zy.symm ▸ ry⟩
  exact ⟨fun e => ⟨(matchOne hf u v).mp (fun _ h => e ▸ h),
    (matchOne hg v u).mp (fun _ h => e.symm ▸ h)⟩,fun ⟨h,k⟩ =>
      ext H fun z => ⟨(matchOne hf u v).mpr h z,(matchOne hg v u).mpr k z⟩⟩

def ComputedRankLabel (B C E i D U : V) : Prop :=
  ∃ J f, val B D J ∧ val J i f ∧ RosterLabelSet C E i f U

def computedRankLabelF (B C E i D U : Nat) : F :=
  ex (ex (both (valF (B+2) (D+2) 1) (both (valF 1 (i+2) 0)
    (rosterLabelSetF (C+2) (E+2) (i+2) 0 (U+2)))))

theorem computedRankLabelS (s : Nat → V) (B C E i D U : Nat) :
    sat (computedRankLabelF B C E i D U) s ↔
      ComputedRankLabel (s B) (s C) (s E) (s i) (s D) (s U) := by
  simp only [computedRankLabelF,ComputedRankLabel,exS,andS,valS,rosterLabelSetS,push]

def ComputedLabelRow (X B C E i f : V) : Prop :=
  fam f (el X) ∧ ∀ D U, val f D U ↔ D ∈ X ∧ ComputedRankLabel B C E i D U

def computedLabelRowF (X B C E i f : Nat) : F :=
  both (rankFamF X f) (.all (.all (iffF (valF (f+2) 1 0)
    (both (.mem 1 (X+2)) (computedRankLabelF (B+2) (C+2) (E+2) (i+2) 1 0)))))

theorem computedLabelRowS (s : Nat → V) (X B C E i f : Nat) :
    sat (computedLabelRowF X B C E i f) s ↔
      ComputedLabelRow (s X) (s B) (s C) (s E) (s i) (s f) := by
  simp only [computedLabelRowF,ComputedLabelRow,andS,rankFamS,sat,iffS,valS,
    computedRankLabelS,push]

theorem actualRankLabels (H : ZF V) {w a L C E Q W A G K M P X B : V}
    (tw : tower w a L C E Q) (hb : fam B (el X))
    (eb : ∀ D J, val B D J ↔ D ∈ X ∧ RawEvaluation w C a L W A G K M P D J) :
    ∃ F', RankLabels X a F' ∧ ∀ i f, val F' i f ↔ i ∈ a ∧ ComputedLabelRow X B C E i f := by
  have hrow (i : V) (ia : i ∈ a) : ∃ f, ∀ f', ComputedLabelRow X B C E i f' ↔ f' = f := by
    obtain ⟨f,gf,ef⟩ := makeGraph (A := el X) (B := fun _ => True) H
      ⟨X,fun _ => Iff.rfl⟩ (ComputedRankLabel B C E i)
      (ex (both (pairF 1 2 0) (computedRankLabelF 3 4 5 6 2 0)))
      (push B (push C (push E fun _ => i))) (by intros; simp only [exS,andS,pairS,computedRankLabelS,push])
      (fun _ _ _ _ => trivial) (by
        intro D DX
        obtain ⟨J,bj⟩ := total hb DX
        have ev := ((eb D J).mp bj).2
        obtain ⟨g,ig⟩ := total ev.1 ia
        have rg := (ev.2 i g ia ig).choose_spec.2.1
        obtain ⟨U,eu⟩ := rosterLabelSetExists H rg (rowSet tw.1 (.inl ia))
        refine ⟨U,fun T => ⟨?_,fun e => ⟨J,g,bj,ig,(eu T).mpr e⟩⟩⟩
        rintro ⟨J',g',bj',ig',tz⟩
        have jj := unique hb bj' bj
        subst J'
        have gg := unique ev.1 ig' ig
        subst g'
        exact (eu T).mp tz)
    exact ⟨f,fun z => ⟨fun ⟨gz,ez⟩ => graphValUnique H gz gf
      (fun D U => (ez D U).trans (ef D U).symm),fun e => e.symm ▸ ⟨gf,ef⟩⟩⟩
  obtain ⟨F',gF,eF⟩ := makeGraph (A := el a) (B := fun _ => True) H
    ⟨a,fun _ => Iff.rfl⟩ (ComputedLabelRow X B C E)
    (ex (both (pairF 1 2 0) (computedLabelRowF 3 4 5 6 2 0)))
    (push X (push B (push C fun _ => E))) (by intros; simp only [exS,andS,pairS,computedLabelRowS,push])
    (fun _ _ _ _ => trivial) hrow
  exact ⟨F',⟨gF,fun i f v => ((eF i f).mp v).2.1⟩,eF⟩

end IU4102.Native
