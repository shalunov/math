import IU881ObsPull
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}

/-- The total need not be one. Every value has an independent unit bound. -/
def FiniteCutLaw (M : Model.{u}) (μ : M.obj) :=
  Maps M (ActualBorel M) (NumberCuts M) μ ∧ read M μ M.empty = M.empty ∧
  (∀ X, M.mem X (ActualBorel M) → M.sub (read M μ X) (CutOne M)) ∧
  ∀ F, Maps M M.omega (ActualBorel M) F → DisjointRoster M F →
    read M μ (RosterUnion M F) = CountableCutSum M (Values M μ F)

theorem law_values (m : Maps M (ActualBorel M) (NumberCuts M) μ)
    (u : Maps M M.omega (ActualBorel M) F) :
    Maps M M.omega (NumberCuts M) (Values M μ F) :=
  maps_of_graph (internal_graph_spec ((V.const μ).rd ((V.const F).rd (V.root M))))
    (fun i h => m.2 _ (u.2 i h))

theorem law_add (m : FiniteCutLaw M μ) (x : M.mem X (ActualBorel M))
    (y : M.mem Y (ActualBorel M)) (d : ∀ t, ¬ (M.mem t X ∧ M.mem t Y)) :
    read M μ (TapeUnion M X Y) = CutAdd M (read M μ X) (read M μ Y) := by
  let H := Values M μ (TwoRoster M X Y)
  have b := twoRoster_borel x y
  have g : Maps M M.omega (NumberCuts M) H := law_values m.1 b
  have a := m.1.2 _ x
  have c := m.1.2 _ y
  have hx : SumTo M H 1 = read M μ X := by
    change SumTo M H (S 0) = _
    rw [sumTo_succ g,sumTo_zero g,values_read,twoRoster_read,ite_eq_left rfl,
      cutAdd_comm (numerical_zero M) a,cut_add_zero a]
  have hy : SumTo M H (S 1) = CutAdd M (read M μ X) (read M μ Y) := by
    rw [sumTo_succ g,hx,values_read,twoRoster_read,ite_eq_right nz,ite_eq_left rfl]
  have fixed (j : N M) : 1 < j → SumTo M H j = SumTo M H (S 1) := by
    apply D.ind (r:=fun k => (1 : N M) < k → SumTo M H k = SumTo M H (S 1)) _ _ _ j
    · have i := Num.norm (V.root M)
      exact ((Num.const 1).lt i).imp ((vSumTo (V.const H) i).eq (V.const _))
    · exact fun h => (lt0 _ h).elim
    intro i ih h
    rcases ltS.mp h with rfl|u
    · rfl
    have t : read M H i.v = M.empty := by
      rw [values_read,twoRoster_read,ite_eq_right (show i ≠ 0 from fun z => lt0 _ (z ▸ u)),
        ite_eq_right (Ne.symm (ne_of_lt u)),m.2.1]
    rw [sumTo_succ g,t,cut_add_zero (sumTo_mem g _),ih u]
  have eq := m.2.2.2 _ b (twoRoster_disjoint d)
  rw [twoRoster_union ((actualBorel_spec _).mp x).1 ((actualBorel_spec _).mp y).1] at eq
  rw [eq,← hy]
  apply M.ext
  intro t
  rw [countableCutSum_has]
  refine ⟨?_,fun z => ⟨S 1,z⟩⟩
  rintro ⟨i,u⟩
  rcases split_lt (1 : N M) i with h|(rfl|h)
  · rwa [fixed _ h] at u
  · rw [hy]; rw [hx] at u; exact cut_add_increasing a c _ u
  have z : i = 0 := (ltS.mp h).resolve_right (lt0 _)
  rw [z,sumTo_zero g] at u
  exact (M.empty_spec t u).elim

theorem split_diff (h : M.sub Y X) : TapeUnion M (ClopenDiff M X Y) Y = X := by
  apply M.ext
  intro t
  rw [tapeUnion_spec,clopenDiff_spec]
  exact ⟨fun u => u.elim And.left (h t),fun u => (Classical.em (M.mem t Y)).elim Or.inr
    (fun v => .inl ⟨u,v⟩)⟩

theorem disjoint_diff (X Y : M.obj) : ∀ t, ¬ (M.mem t (ClopenDiff M X Y) ∧ M.mem t Y) :=
  fun _ u => ((clopenDiff_spec _ _ _).mp u.1).2 u.2

theorem law_diff (m : FiniteCutLaw M μ) (v : FiniteCutLaw M ν)
    (x : M.mem X (ActualBorel M)) (y : M.mem Y (ActualBorel M)) (s : M.sub Y X)
    (h : read M μ X = read M ν X) (k : read M μ Y = read M ν Y) :
    read M μ (ClopenDiff M X Y) = read M ν (ClopenDiff M X Y) := by
  have d := borel_diff_two x y
  have a := law_add m d y (disjoint_diff X Y)
  have b := law_add v d y (disjoint_diff X Y)
  rw [split_diff s,h] at a
  rw [split_diff s,← k] at b
  have f := a.symm.trans b
  have l := bounded_cut_cancel _ _ _ (m.1.2 _ d) (v.1.2 _ d) (m.1.2 _ y)
    (m.2.2.1 _ d) (v.2.2.1 _ d) (m.2.2.1 _ y) (fun _ i => f ▸ i)
  have r := bounded_cut_cancel _ _ _ (v.1.2 _ d) (m.1.2 _ d) (m.1.2 _ y)
    (v.2.2.1 _ d) (m.2.2.1 _ d) (m.2.2.1 _ y) (fun _ i => f.symm ▸ i)
  exact M.ext _ _ fun t => ⟨l t,r t⟩

/-- Finite-law adaptation of IU862LawCode.probability_eq_of_cylinders.
The zero-depth cylinder determines the two total masses. -/
theorem law_total (h : ∀ n r, read M μ (TapeCylinder M n r) = read M ν (TapeCylinder M n r)) :
    read M μ (IU882.C M) = read M ν (IU882.C M) := by
  simpa only [tapeCylinder_zero] using h 0 (zeroTape M)

theorem finite_eq_of_cylinders (m : FiniteCutLaw M μ) (v : FiniteCutLaw M ν)
    (h : ∀ n r, read M μ (TapeCylinder M n r) = read M ν (TapeCylinder M n r)) : μ = ν := by
  have totals := law_total h
  obtain ⟨P,t⟩ := sep (ActualBorel M) (dCylinderAgreement μ ν)
  have sub : M.sub P (ActualBorel M) := fun _ i => ((t _).mp i).1
  have top : M.mem (IU882.C M) P := by
    refine (t _).mpr ⟨(actualBorel_sigma M).2.1,fun n r => ?_⟩
    rw [meet_top (native_borel_cylinder n r)]
    rcases casesN n with u|_
    · rw [u,tapeCylinder_zero]; exact totals
    exact h n r
  have diff (U V) (u : M.mem U P) (w : M.mem V P) (s : M.sub V U) :
      M.mem (ClopenDiff M U V) P := by
    obtain ⟨a,b⟩ := (t _).mp u
    obtain ⟨c,d⟩ := (t _).mp w
    refine (t _).mpr ⟨borel_diff_two a c,fun n r => ?_⟩
    rw [meet_diff]
    have j := native_borel_cylinder n r
    apply law_diff m v (borel_meet j a) (borel_meet j c) _ (b n r) (d n r)
    intro i z
    rw [tapeMeet_spec] at z ⊢
    exact ⟨z.1,s _ z.2⟩
  have un (F) (u : Maps M M.omega P F) (d : DisjointRoster M F) : M.mem (RosterUnion M F) P := by
    have g : Maps M M.omega (ActualBorel M) F := ⟨u.1,fun j l => sub _ (u.2 j l)⟩
    refine (t _).mpr ⟨(actualBorel_sigma M).2.2.2 F g,fun n r => ?_⟩
    obtain ⟨H,b,j,w,k⟩ := meet_disjoint_union d (TapeCylinder M n r)
    have z : Maps M M.omega (ActualBorel M) H := by
      refine ⟨b,fun i hi => ?_⟩
      change M.mem (read M H (N.v (M:=M) ⟨i,hi⟩)) _
      rw [w]
      exact borel_meet (native_borel_cylinder n r) (g.2 i hi)
    have q : Values M μ H = Values M ν H := by
      apply maps_ext (law_values m.1 z) (law_values v.1 z)
      intro i hi
      let l : N M := ⟨i,hi⟩
      change read M (Values M μ H) l.v = read M (Values M ν H) l.v
      rw [values_read,values_read,w]
      exact ((t _).mp (u.2 i hi)).2 n r
    rw [← k,m.2.2.2 _ z j,v.2.2.2 _ z j,q]
  have cyl (n : N M) (r : Real M) : Preserves M P (TapeCylinder M n r) := by
    intro X b
    obtain ⟨u,w⟩ := (t _).mp b
    refine (t _).mpr ⟨borel_meet u (native_borel_cylinder n r),fun k l => ?_⟩
    rw [meet_sym X,← meet_assoc]
    rcases total k n with o|o
    · rcases meet_cylinder_sub o l r with f|f
      · rw [f,meet_empty_left,m.2.1,v.2.1]
      rw [f]; exact w n r
    rw [meet_sym (TapeCylinder M k l)]
    rcases meet_cylinder_sub (.inr o) r l with f|f
    · rw [f,meet_empty_left,m.2.1,v.2.1]
    rw [f]; exact w k l
  apply maps_ext m.1 v.1
  intro X b
  have c := sigma_preserves sub diff un cyl X b _ top
  rw [meet_sym,meet_top b] at c
  have u := ((t _).mp c).2 0 (zeroTape M)
  rwa [tapeCylinder_zero,meet_sym,meet_top b] at u
end IU881.Freeze
