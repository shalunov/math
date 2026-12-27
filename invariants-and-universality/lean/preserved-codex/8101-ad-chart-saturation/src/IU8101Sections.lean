import IU8101Windows

/-! Fixed Borel sections in the original countable product. At precision
n the neighbourhood restricts just coordinates below n, to radius 2^-n.
On bounded index sets this gives the finite product chart used above. -/
open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 5100

def piChart (M : Model.{u}) (X Dm I : M.obj) : Chart M where
  X := Pt M (Part M X I)
  addr := Subtype.val
  box := Part M X I
  bound := Subtype.property
  near := fun x y n => ∀ i : N M, M.mem i.v I → i < n →
    Close M (read M Dm i.v) n (read M x.val i.v) (read M y.val i.v)

variable {X Dm C R E I J K U x y : M.obj}

theorem bounded_chart (p : Codes M X Dm C R) {n : N M} (a : M.sub I (initial M n.v))
    (P : Pt M (Part M X I) → Prop) :
    (product M X Dm I).Borel P ↔ (piChart M X Dm I).Borel P := by
  let f : Chart.Continuous (product M X Dm I) (piChart M X Dm I) :=
    ⟨id,id,fun v => v,fun _ => rfl,fun _ k => ⟨k,fun _ h i u _ => h i u⟩⟩
  let g : Chart.Continuous (piChart M X Dm I) (product M X Dm I) :=
    ⟨id,id,fun v => v,fun _ => rfl,fun z k => ⟨plus n k,fun w h i hi =>
      (p.atCoord i).dist.antitone (((mem_part _ _ _ _).mp z.property).2 _ hi)
        (((mem_part _ _ _ _).mp w.property).2 _ hi) (leQ _ _)
        (h i hi (tll ((lt_prefix n i).mp (a _ hi)) (leP _ _)))⟩⟩
  exact ⟨fun b => g.preimage b,fun b => f.preimage b⟩

def restrictMap (X Dm : M.obj) (a : M.sub I K) :
    Chart.Continuous (piChart M X Dm K) (piChart M X Dm I) where
  map := fun x => ⟨_,rest_mem a x.property⟩
  raw := rest M I
  defn := fun v => restV (V.const _) v
  correct := fun _ => rfl
  mod := by
    intro x n
    refine ⟨n,fun y h i hi l => ?_⟩
    change Close M _ _ (read M (rest M I x.val) i.v) (read M (rest M I y.val) i.v)
    rw [(rest_spec _ _ _).2 _ hi,(rest_spec _ _ _).2 _ hi]
    exact h i (a _ hi) l

theorem finite_cylinder (p : Codes M X Dm C R) {n : N M} (a : M.sub I (initial M n.v))
    (b : (product M X Dm I).Borel ((product M X Dm I).test U)) :
    (piChart M X Dm M.omega).Borel (fun z => M.mem (rest M I z.val) U) :=
  (restrictMap X Dm (I:=I) (K:=M.omega) (fun i t => prefix_sub n i (a i t))).preimage
    ((bounded_chart p a _).mp b)

def Split (M : Model.{u}) (I J : M.obj) :=
  M.sub I M.omega ∧ ∀ i, M.mem i J ↔ M.mem i M.omega ∧ ¬ M.mem i I

def tail (n : N M) := Chart.part M M.omega (fun i => ¬ M.mem i (initial M n.v))

theorem split_tail (n : N M) : Split M (initial M n.v) (tail n) :=
  ⟨prefix_sub n,Chart.part_spec ((V.root M).mem (V.const (initial M n.v))).neg⟩

theorem patchV (I : M.obj) {x y : Γ → M.obj} (u : V A x) (v : V A y) :
    V A (fun a => patch M I (y a) (x a)) := by
  unfold patch tab
  apply V.pick (V.const _)
  apply D.all
  apply D.iff ((V.last _).mem (V.last _).up)
  apply D.ex
  let i := V.last A.up.up
  exact (i.mem (V.const _)).and ((V.last _).up.eq (i.ord
    (V.ite (i.mem (V.const I)) (u.up.up.up.rd i) (v.up.up.up.rd i))))

theorem join_product (a : Split M I J) (hx : M.mem x (Part M X I)) (hy : M.mem y (Part M X J)) :
    M.mem (patch M I y x) (Part M X M.omega) ∧
    rest M I (patch M I y x) = x ∧ rest M J (patch M I y x) = y := by
  obtain ⟨u,k⟩ := (mem_part _ _ _ _).mp hx
  obtain ⟨v,l⟩ := (mem_part _ _ _ _).mp hy
  have s := patch_spec M I y x
  refine ⟨(mem_part _ _ _ _).mpr ⟨s.1,fun i hi => ?_⟩,?_,?_⟩
  · rw [s.2 _ hi]
    by_cases h : M.mem i I
    · rw [ite_eq_left h]; exact k _ h
    · rw [ite_eq_right h]; exact l _ ((a.2 _).mpr ⟨hi,h⟩)
  · apply On.ext (rest_spec _ _ _).1 u
    intro i hi
    rw [(rest_spec _ _ _).2 _ hi,s.2 _ (a.1 _ hi),ite_eq_left hi]
  · apply On.ext (rest_spec _ _ _).1 v
    intro i hi
    obtain ⟨b,c⟩ := (a.2 _).mp hi
    rw [(rest_spec _ _ _).2 _ hi,s.2 _ b,ite_eq_right c]

theorem join_quotient (a : Split M I J) (hx : M.mem x (Part M X I)) (hy : M.mem y (Part M X J))
    (E : M.obj) :
    rest M I (q M X E M.omega (patch M I y x)) = q M X E I x ∧
    rest M J (q M X E M.omega (patch M I y x)) = q M X E J y := by
  obtain ⟨_,u,v⟩ := join_product a hx hy
  have j : M.sub J M.omega := fun i t => ((a.2 i).mp t).1
  rw [← q_rest a.1,← q_rest j,u,v]
  exact ⟨rfl,rfl⟩

def insertHead (p : Codes M X Dm C R) (a : Split M I J) (hx : M.mem x (Part M X I)) :
    Chart.Continuous (piChart M X Dm J) (piChart M X Dm M.omega) where
  map := fun y => ⟨_,(join_product a hx y.property).1⟩
  raw := fun y => patch M I y x
  defn := fun v => patchV _ (V.const _) v
  correct := fun _ => rfl
  mod := by
    intro y n
    refine ⟨n,fun z h i hi l => ?_⟩
    change Close M _ _ (read M (patch M I y.val x) i.v) (read M (patch M I z.val x) i.v)
    rw [(patch_spec _ _ _ _).2 i.v hi,(patch_spec _ _ _ _).2 i.v hi]
    by_cases k : M.mem i.v I
    · rw [ite_eq_left k,ite_eq_left k]
      have b := ((mem_part _ _ _ _).mp hx).2 _ k
      have d := (p.atCoord i).dist
      exact (d.balls _ _ _ b b).mpr (d.diag _ _ b)
    · rw [ite_eq_right k,ite_eq_right k]
      exact h i ((a.2 _).mpr ⟨hi,k⟩) l

def sectionAt (M : Model.{u}) (X I J U x : M.obj) :=
  Chart.part M (Part M X J) (fun y => M.mem (patch M I y x) U)

theorem sectionV (X I J U : M.obj) {x : Γ → M.obj} (v : V A x) :
    V A (fun a => sectionAt M X I J U (x a)) :=
  cutV (C:=piChart M X M.empty J) (T:=fun a y => M.mem (patch M I y (x a)) U)
    ((patchV I v.up.up (V.last _)).mem (V.const U))

theorem section_spec (M : Model.{u}) (X I J U x y : M.obj) :
    M.mem y (sectionAt M X I J U x) ↔ M.mem y (Part M X J) ∧ M.mem (patch M I y x) U :=
  Chart.part_spec ((patchV I (V.const x) (V.root M)).mem (V.const U)) y

theorem section_table (p : Codes M X Dm C R) (a : Split M I J)
    (b : (piChart M X Dm M.omega).Borel ((piChart M X Dm M.omega).test U)) :
    ∃ F, On M (Part M X I) F ∧ ∀ x, M.mem x (Part M X I) →
      (piChart M X Dm J).Borel ((piChart M X Dm J).test (read M F x)) ∧
      ∀ y, M.mem y (read M F x) ↔ M.mem y (Part M X J) ∧ M.mem (patch M I y x) U := by
  have z := tab_spec (Part M X I) (sectionV X I J U (V.root M))
  refine ⟨_,z.1,fun x hx => ?_⟩
  rw [z.2 x hx]
  refine ⟨?_,section_spec _ _ _ _ _ _⟩
  intro S σ
  obtain ⟨E,e,r⟩ := (insertHead p a hx).preimage b S σ
  exact ⟨E,e,fun y => (r y).trans ((and_iff_right y.property).symm.trans
    (section_spec _ _ _ _ _ _ _).symm)⟩

end IU8101.FO
