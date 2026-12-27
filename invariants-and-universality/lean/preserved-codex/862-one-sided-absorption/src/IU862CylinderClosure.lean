import IU862LiftCutOpen

/-! A probability graph is determined by its values on actual internal
cylinders. All families in the closure argument are membership objects. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200


theorem borel_meet {X Y : M.obj} (x : M.mem X (ActualBorel M)) (y : M.mem Y (ActualBorel M)) :
    M.mem (TapeMeet M X Y) (ActualBorel M) := by
  have e : ClopenDiff M X (ClopenDiff M X Y) = TapeMeet M X Y := by
    apply M.ext
    intro p
    simp only [clopenDiff_spec,tapeMeet_spec]
    exact and_congr_right fun h => by rw [and_iff_right h,not_not]
  rw [← e]
  exact borel_diff_two x (borel_diff_two x y)

theorem meet_sym (X Y : M.obj) : TapeMeet M X Y = TapeMeet M Y X := by
  apply M.ext
  intro p
  rw [tapeMeet_spec,tapeMeet_spec,and_comm]

theorem meet_assoc (X Y Z : M.obj) :
    TapeMeet M (TapeMeet M X Y) Z = TapeMeet M X (TapeMeet M Y Z) := by
  apply M.ext
  intro p
  simp only [tapeMeet_spec,and_assoc]

theorem meet_diff (X Y Z : M.obj) :
    TapeMeet M X (ClopenDiff M Y Z) =
      ClopenDiff M (TapeMeet M X Y) (TapeMeet M X Z) := by
  apply M.ext
  intro p
  simp only [tapeMeet_spec,clopenDiff_spec,and_assoc]
  exact and_congr_right fun h => by rw [and_iff_right h]

theorem meet_top {X : M.obj} (x : M.mem X (ActualBorel M)) :
    TapeMeet M X (C M) = X := by
  exact M.ext _ _ fun p => (tapeMeet_spec _ _ _).trans
    ⟨And.left,fun h => ⟨h,((actualBorel_spec X).mp x).1 _ h⟩⟩

theorem meet_disjoint_union {G : M.obj} (d : DisjointRoster M G) (X : M.obj) :
    ∃ F, GraphOn M M.omega F (IU823FO.read M F) ∧ DisjointRoster M F ∧
      (∀ i : N M, IU823FO.read M F i.v = TapeMeet M X (IU823FO.read M G i.v)) ∧
      RosterUnion M F = TapeMeet M X (RosterUnion M G) := by
  obtain ⟨F,f,e⟩ := realize M.omega (M.power X) _
    (vTapeMeet (V.const X) ((V.const G).rd (V.root M)))
    (fun _ _ => (M.power_spec _ _).mpr (fun _ h => ((tapeMeet_spec _ _ _).mp h).1))
  refine ⟨F,f.1,?_,fun i => e _ i.ok,?_⟩
  · intro i j ij p h
    rw [e _ i.ok,e _ j.ok,tapeMeet_spec,tapeMeet_spec] at h
    exact d i j ij p ⟨h.1.2,h.2.2⟩
  · apply M.ext
    intro p
    rw [rosterUnion_spec,tapeMeet_spec,rosterUnion_spec]
    constructor
    · rintro ⟨hp,i,h⟩
      rw [e _ i.ok,tapeMeet_spec] at h
      exact ⟨h.1,hp,i,h.2⟩
    · rintro ⟨h,hp,i,hi⟩
      exact ⟨hp,i,by rw [e _ i.ok,tapeMeet_spec];exact ⟨h,hi⟩⟩

theorem meet_cylinder_sub {n k : N M} (h : n ≤ k) (r s : Real M) :
    TapeMeet M (TapeCylinder M n r) (TapeCylinder M k s) = M.empty ∨
    TapeMeet M (TapeCylinder M n r) (TapeCylinder M k s) = TapeCylinder M k s := by
  by_cases u : TapePrefix M n r s
  · right
    apply M.ext
    intro p
    rw [tapeMeet_spec,tapeCylinder_spec,tapeCylinder_spec]
    exact ⟨And.right,fun a => ⟨⟨a.1,fun i hi => (u i hi).trans (a.2 i (tll hi h))⟩,a⟩⟩
  · left
    apply M.ext
    intro p
    rw [tapeMeet_spec,tapeCylinder_spec,tapeCylinder_spec]
    exact iff_of_false (fun a => u (fun i hi =>
      (a.1.2 i hi).trans (a.2.2 i (tll hi h)).symm)) (M.empty_spec _)

def Preserves (M : Model.{u}) (P X : M.obj) :=
  ∀ B, M.mem B P → M.mem (TapeMeet M B X) P

theorem dPreserves {Γ : Type u} {A : Ctx M Γ} (P : M.obj)
    {f : Γ → M.obj} (d : V A f) : D A (fun x => Preserves M P (f x)) := by
  unfold Preserves
  apply D.all
  exact ((V.last _).mem (V.const P)).imp ((vTapeMeet (V.last _) d.up).mem (V.const P))

/-- Intersections against P turn nested-difference and disjoint-union
closure into a sigma algebra, including unions of arbitrary coded families. -/
theorem sigma_preserves {P : M.obj}
    (sub : M.sub P (ActualBorel M))
    (diff : ∀ X Y, M.mem X P → M.mem Y P → M.sub Y X → M.mem (ClopenDiff M X Y) P)
    (un : ∀ F, Maps M M.omega P F → DisjointRoster M F → M.mem (RosterUnion M F) P)
    (cy : ∀ n r, Preserves M P (TapeCylinder M n r)) :
    ∀ X, M.mem X (ActualBorel M) → Preserves M P X := by
  obtain ⟨Q,q⟩ := sep (ActualBorel M) (dPreserves P (V.root M))
  have top : M.mem (C M) Q := by
    refine (q _).mpr ⟨(actualBorel_sigma M).2.1,fun B b => ?_⟩
    rwa [meet_top (sub _ b)]
  have meet {X Y : M.obj} (x : M.mem X Q) (y : M.mem Y Q) : M.mem (TapeMeet M X Y) Q := by
    obtain ⟨a,h⟩ := (q _).mp x
    obtain ⟨b,k⟩ := (q _).mp y
    exact (q _).mpr ⟨borel_meet a b,fun B e => by rw [← meet_assoc];exact k _ (h _ e)⟩
  have comp {X : M.obj} (x : M.mem X Q) : M.mem (ClopenDiff M (C M) X) Q := by
    obtain ⟨a,k⟩ := (q _).mp x
    refine (q _).mpr ⟨(actualBorel_sigma M).2.2.1 _ a,fun B b => ?_⟩
    rw [meet_diff,meet_top (sub _ b)]
    exact diff _ _ b (k _ b) (fun z hz => ((tapeMeet_spec _ _ z).mp hz).1)
  have minus {X Y : M.obj} (x : M.mem X Q) (y : M.mem Y Q) :
      M.mem (ClopenDiff M X Y) Q := by
    have e : ClopenDiff M X Y = TapeMeet M X (ClopenDiff M (C M) Y) := by
      apply M.ext
      intro p
      rw [clopenDiff_spec,tapeMeet_spec,clopenDiff_spec]
      exact and_congr_right fun h => (and_iff_right
        (((actualBorel_spec _).mp ((q _).mp x).1).1 p h)).symm
    rw [e]
    exact meet x (comp y)
  have duo {X Y : M.obj} (x : M.mem X Q) (y : M.mem Y Q) :
      M.mem (TapeUnion M X Y) Q := by
    have e : TapeUnion M X Y = ClopenDiff M (C M)
        (TapeMeet M (ClopenDiff M (C M) X) (ClopenDiff M (C M) Y)) := by
      apply M.ext
      intro z
      rw [tapeUnion_spec,clopenDiff_spec,tapeMeet_spec,clopenDiff_spec,clopenDiff_spec]
      have hx := ((actualBorel_spec _).mp ((q _).mp x).1).1 z
      have hy := ((actualBorel_spec _).mp ((q _).mp y).1).1 z
      grind
    rw [e]
    exact comp (meet (comp x) (comp y))
  have family {G : M.obj} (g : Maps M M.omega Q G) (d : DisjointRoster M G) :
      M.mem (RosterUnion M G) Q := by
    refine (q _).mpr ⟨(actualBorel_sigma M).2.2.2 G ⟨g.1,fun i h =>
      ((q _).mp (g.2 i h)).1⟩,fun B b => ?_⟩
    obtain ⟨F,f,h,e,u⟩ := meet_disjoint_union d B
    rw [←u]
    apply un F _ h
    refine ⟨f,fun i hi => ?_⟩
    let n : N M := ⟨i,hi⟩
    change M.mem (IU823FO.read M F n.v) P
    rw [e]
    exact ((q _).mp (g.2 i hi)).2 B b
  have sigma : ModelSigma M Q := by
    refine ⟨fun _ h => (actualBorel_sigma M).1 _ ((q _).mp h).1,top,fun _ => comp,?_⟩
    intro G g
    have a (i : N M) := ((actualBorel_spec _).mp ((q _).mp (g.2 _ i.ok)).1).1
    have k (n : N M) : M.mem (PrefixUnion M G n) Q := by
      apply D.ind (r := fun j => M.mem (PrefixUnion M G j) Q)
        ((vPrefixUnion (V.const G) (Num.norm (V.root M))).mem (V.const Q)) _ _ n
      · rw [prefixUnion_zero]
        have e : ClopenDiff M (C M) (C M) = M.empty := M.ext _ _ fun z =>
          (clopenDiff_spec _ _ z).trans (iff_of_false (fun h => h.2 h.1) (M.empty_spec z))
        exact e ▸ comp top
      · intro i ih
        have e : PrefixUnion M G (S i) =
            TapeUnion M (PrefixUnion M G i) (IU823FO.read M G i.v) :=
          M.ext _ _ fun z => (prefixUnion_succ G i (a i) z).trans (tapeUnion_spec _ _ _).symm
        rw [e]
        exact duo ih (g.2 _ i.ok)
    rw [← disjointize_union G]
    apply family _ (disjointize_disjoint a)
    refine ⟨(disjointize_maps a).1,fun i hi => ?_⟩
    let n : N M := ⟨i,hi⟩
    change M.mem (IU823FO.read M (Disjointize M G) n.v) Q
    rw [disjointize_read]
    exact minus (g.2 _ hi) (k n)
  intro X x
  exact ((q _).mp ((actualBorel_cyl_iff X).mp x Q sigma (fun n r =>
    (q _).mpr ⟨native_borel_cylinder n r,cy n r⟩))).2

end IU862.Native.Bridge
end
