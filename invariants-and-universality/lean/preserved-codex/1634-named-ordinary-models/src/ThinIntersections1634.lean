import ThinGrid1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t p A R D S V Y i j U : ZFSet.{u}} {P : Plain M a b c}

def RecordsBoth (M b S i j U : ZFSet.{u}) :=
  ∀ x ∈ M, x ∈ b → (x ∈ U ↔ pair i x ∈ S ∧ pair j x ∈ S)

def PairValue (M b R S i j U : ZFSet.{u}) (k : Bool) :=
  match k with
  | true => RecordsBoth M b S i j U
  | false => (∀ x ∈ M, x ∈ U → pair i x ∈ R) ∧ Width M U omega ∧ ¬ RecordsBoth M b S i j U

def PairedMark (M b : ZFSet.{u}) (k : Bool) (w z : ZFSet.{u}) :=
  ∃ A ∈ M, ∃ R ∈ M, ∃ D ∈ M, ∃ S ∈ M, Pieces M w A R D S ∧
  ∃ y ∈ M, ∃ U ∈ M, z = pair y U ∧ ∃ i ∈ M, ∃ j ∈ M, y = pair i j ∧
    i ∈ D ∧ j ∈ D ∧ ¬ i = j ∧ PairValue M b R S i j U k

theorem pair_raw {k}
    (m : PairedMark M b k (Raw p A R D S) (pair (pair i j) U)) :
    i ∈ D ∧ j ∈ D ∧ i ≠ j ∧ PairValue M b R S i j U k := by
  obtain ⟨_,_,_,_,_,_,_,_,q,_,_,_,_,e,_,_,_,_,r,h⟩ := m
  obtain ⟨rfl,rfl,rfl,rfl⟩ := pieces_of_raw q
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp r
  exact h

include B in
theorem paired_mem (ym : Y ∈ M) (vm : V ∈ M) (bm : b ∈ M) (k : Bool) :
    relation Y V (PairedMark M b k) ∈ M := by
  have m := B.nat
  apply B.rel ym vm
  unfold PairedMark Pieces
  cases k
  · simp only [PairValue,Width,Coding,RecordsBoth]
    internal_def
  simp only [PairValue,RecordsBoth]
  internal_def

include B in
theorem records_unique {U'} (bm : b ∈ M) (s : U ⊆ b) (t : U' ⊆ b)
    (x : RecordsBoth M b S i j U) (y : RecordsBoth M b S i j U') : U = U' := by
  have k (z) (a : z ∈ b) := (x _ (B.transitive bm a) a).trans (y _ (B.transitive bm a) a).symm
  exact ZFSet.ext fun z => ⟨fun u => (k z (s u)).mp u,fun u => (k z (t u)).mpr u⟩

def DoubleCells (c V : ZFSet.{u}) := prod (prod c c) V

include B in
theorem pair_ban_width (v : Levels M l a b c t) (sub : Y ⊆ P.full.carrier) (w : Pow M b V) :
    BoundedRows M a Y (DoubleCells c V) (relation Y (DoubleCells c V) (PairedMark M b false)) := by
  intro y e
  obtain ⟨p,A,R,D,S,rfl,h⟩ := to_form P (sub e)
  have k := v.steps B
  have rx := v.bc B
  obtain ⟨m,u⟩ := tier_points B k.2.1 rx.2 rx.1 h.outer h.top h.first
  have n : AtMost M omega D := ⟨h.inner,k.1.reduce B h.inner h.second.2.1⟩
  have r := (n.times B n k.1.base).up B k.1
  obtain ⟨C,cm,l,d⟩ := k.1.countable B m.1 m.2
  have s := r.times B (Y := C) ⟨cm,l⟩ k.2.1.base
  refine ⟨_,s.1,?_,s.2,?_⟩
  · intro z t
    obtain ⟨x,j,y,i,rfl⟩ := mem_prod.mp t
    obtain ⟨_,a,_,b,rfl⟩ := mem_prod.mp j
    obtain ⟨ym,ys,_⟩ := (d _).mp i
    exact pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨h.second.1 a,h.second.1 b⟩,
      (w.2 _).mpr ⟨ym,fun _ j => (mem_sep.mp (ys j)).1⟩⟩
  intro z t f
  obtain ⟨x,j,y,i,rfl⟩ := mem_prod.mp t
  obtain ⟨_,_,_,_,rfl⟩ := mem_prod.mp j
  obtain ⟨a,b,_,d'⟩ := pair_raw (rel_mem.mp f).2.2
  have ym := B.transitive w.1 i
  exact pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨a,b⟩,(d _).mpr ⟨ym,
    fun _ g => u _ _ (d'.1 _ (B.transitive ym g) g),
      B.decode_width ym B.nat B.natInfinite.1.1 d'.2.1⟩⟩


include B in
theorem pair_sign_width (v : Levels M l a b c t) (ym : Y ∈ M) (sub : Y ⊆ P.full.carrier)
    (w : Pow M b V) :
    BoundedRows M omega Y (DoubleCells c V) (relation Y (DoubleCells c V) (PairedMark M b true)) := by
  intro y e
  obtain ⟨p,A,R,D,S,rfl,h⟩ := to_form P (sub e)
  let r := Raw p A R D S
  let X := DoubleCells c V
  let F := relation Y X (PairedMark M b true)
  let Z := ZFSet.sep (fun z => pair r z ∈ F) X
  have xm := B.space.prod (B.space.prod v.third.1 v.third.1) w.1
  have rm : r ∈ M := B.transitive ym e
  have fm := paired_mem B ym xm v.second.1 true
  have zm : Z ∈ M := B.sep xm (by internal_def)
  have k := (v.steps B).1
  have n : AtMost M omega D := ⟨h.inner,k.reduce B h.inner h.second.2.1⟩
  have d := n.times B n k.base
  let L := relation (prod D D) Z (fun x z => ∃ U ∈ M, z = pair x U)
  have lm : L ∈ M := B.rel d.1 zm (by internal_def)
  refine ⟨_,zm,fun _ t => (mem_sep.mp t).1,B.image_bound k.base d.1 zm lm d.2 ?_ ?_,
    fun _ x y => mem_sep.mpr ⟨x,y⟩⟩
  · intro x y z a b
    obtain ⟨i,j,U,_,rfl⟩ := rel_mem.mp a
    obtain ⟨_,l,W,_,rfl⟩ := rel_mem.mp b
    obtain ⟨_,_,_,_,rfl⟩ := mem_prod.mp i
    have au := pair_raw (rel_mem.mp (mem_sep.mp j).2).2.2
    have aw := pair_raw (rel_mem.mp (mem_sep.mp l).2).2.2
    exact pair_inj.mpr ⟨rfl,records_unique B v.second.1
      ((w.2 U).mp (pair_mem_prod.mp (mem_sep.mp j).1).2).2
      ((w.2 W).mp (pair_mem_prod.mp (mem_sep.mp l).1).2).2 au.2.2.2 aw.2.2.2⟩
  intro z a
  obtain ⟨x,t,U,u,rfl⟩ := mem_prod.mp (mem_sep.mp a).1
  obtain ⟨_,_,_,_,rfl⟩ := mem_prod.mp t
  obtain ⟨i,j,_⟩ := pair_raw (rel_mem.mp (mem_sep.mp a).2).2.2
  have m := pair_mem_prod.mpr ⟨i,j⟩
  exact ⟨_,m,rel_mem.mpr ⟨m,a,U,B.transitive w.1 u,rfl⟩⟩

end IU1634.Internal
