import IU8101Conditional

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace Category
variable {X Dm C R E W O U L x y z t : M.obj} {h n m : N M}
open ProductSpace

abbrev space (M : Model.{u}) (X Dm C I : M.obj) := ProductSpace.mk X Dm C I
abbrev head (M : Model.{u}) (X Dm C : M.obj) (n : N M) := space M X Dm C (initial M n.v)
abbrev full (M : Model.{u}) (X Dm C : M.obj) := space M X Dm C M.omega

theorem split_window (p : Codes M X Dm C R) (l : n ≤ m) :
    (head M X Dm C m).Divides (initial M n.v) (window n m) := by
  refine ⟨⟨prefix_sub m,R,p⟩,prefix_mono l,fun j => ?_⟩
  constructor
  · intro v
    let i : N M := ⟨j,((window_spec _ _ _).mp v).1⟩
    exact ⟨window_sub _ _ j v,fun g =>
      nlt ((window_mem n m i).mp v).1 ((lt_prefix n i).mp g)⟩
  rintro ⟨v,w⟩
  let i : N M := ⟨j,prefix_sub m j v⟩
  exact (window_mem n m i).mpr ⟨(total n i).resolve_right (fun k => w ((lt_prefix n i).mpr k)),
    (lt_prefix m i).mp v⟩

theorem split_remainder (p : Codes M X Dm C R) (l : n ≤ m) :
    (space M X Dm C (tail n)).Divides (window n m) (tail m) := by
  have a := split_tail n
  have b := split_tail m
  have w := split_window p l
  refine ⟨(full_split p a).second,fun j u => ?_,fun j => ?_⟩
  · exact (a.2 j).mpr ⟨prefix_sub m _ (w.other _ u),((w.right j).mp u).2⟩
  change M.mem j (tail m) ↔ M.mem j (tail n) ∧ ¬ M.mem j (window n m)
  rw [b.2,a.2,w.right]
  exact ⟨fun u => ⟨⟨u.1,fun k => u.2 (prefix_mono l _ k)⟩,fun k => u.2 k.1⟩,
    fun u => ⟨u.1.1,fun k => u.2 ⟨k,u.1.2⟩⟩⟩

def Good (M : Model.{u}) (X Dm C W : M.obj) (n : N M) (x : M.obj) :=
  (full M X Dm C).Positive (initial M n.v) (tail n) W x

def Eligible (M : Model.{u}) (X Dm C W L : M.obj) (n m : N M) :=
  Chart.part M (Part M X (initial M m.v)) (fun z =>
    M.mem z (read M L (cp n m).v) ∧ Good M X Dm C W m z)

theorem eligible_spec (M : Model.{u}) (X Dm C W L : M.obj) (n m : N M) (z : M.obj) :
    M.mem z (Eligible M X Dm C W L n m) ↔ M.mem z (Part M X (initial M m.v)) ∧
      M.mem z (read M L (cp n m).v) ∧ Good M X Dm C W m z :=
  Chart.part_spec (((V.root M).mem (V.const _)).and ((full M X Dm C).positiveD _ _
    (V.const _) (V.root M))) _

theorem eligible_borel (ad : AD M) (p : Codes M X Dm C R)
    (w : (piChart M X Dm M.omega).Borel ((piChart M X Dm M.omega).test W))
    (l : (product M X Dm (initial M m.v)).Borel
      ((product M X Dm (initial M m.v)).test (read M L (cp n m).v))) :
    (piChart M X Dm (initial M m.v)).Borel
      ((piChart M X Dm (initial M m.v)).test (Eligible M X Dm C W L n m)) := by
  have a := (full_split p (split_tail m)).positive_test ad w
  have b : M.sub (initial M m.v) (initial M m.v) := fun _ t => t
  have g := test_of_borel (C:=piChart M X Dm (initial M m.v))
    (P:=fun x => M.mem x (read M L (cp n m).v))
    ((V.root M).mem (V.const _)) ((bounded_chart p b _).mp l)
  intro S σ
  obtain ⟨H,v,t⟩ := (g.and a).borel S σ
  exact ⟨H,v,fun z => (t z).trans ((and_iff_right z.property).symm.trans
    (eligible_spec _ _ _ _ _ _ _ _ _).symm)⟩

def GDelta (M : Model.{u}) (X Dm W O : M.obj) :=
  On M M.omega O ∧
  (∀ n : N M, (piChart M X Dm M.omega).IsOpen ((piChart M X Dm M.omega).test (read M O n.v))) ∧
  (∀ n m : N M, n ≤ m → ∀ x, M.mem x (Part M X M.omega) → M.mem x (read M O m.v) →
    M.mem x (read M O n.v)) ∧
  ∀ x, M.mem x (Part M X M.omega) → (M.mem x W ↔ ∀ n : N M, M.mem x (read M O n.v))

theorem GDelta.borel (g : GDelta M X Dm W O) :
    (piChart M X Dm M.omega).Borel ((piChart M X Dm M.omega).test W) := by
  have w : Test (piChart M X Dm M.omega) (fun x => ∀ n : N M, M.mem x (read M O n.v)) :=
    test_all (fun n v => v.mem ((V.const O).rd n.v)) (fun n =>
      test_open ((V.root M).mem (V.const _)) (g.2.1 n))
  exact (w.on_chart (Q:=fun x => M.mem x W) ((V.root M).mem (V.const _))
    (fun z => (g.2.2.2 _ z.property).symm)).borel

def BoxTable (M : Model.{u}) (X Dm O L : M.obj) :=
  On M M.omega L ∧ ∀ n m : N M,
    read M L (cp n m).v = boxes M X Dm (initial M m.v) (read M O n.v)

theorem GDelta.table (g : GDelta M X Dm W O) (p : Codes M X Dm C R) :
    ∃ L, BoxTable M X Dm O L := by
  obtain ⟨L,e,l,_⟩ := boxes_table p O g.2.1
  exact ⟨L,e,fun n m => (l n m).1⟩

theorem BoxTable.borel (l : BoxTable M X Dm O L) (p : Codes M X Dm C R) (n m : N M) :
    (product M X Dm (initial M m.v)).Borel
      ((product M X Dm (initial M m.v)).test (read M L (cp n m).v)) := by
  rw [l.2]
  exact boxes_borel p (prefix_sub m) _
end Category
end IU8101.FO
