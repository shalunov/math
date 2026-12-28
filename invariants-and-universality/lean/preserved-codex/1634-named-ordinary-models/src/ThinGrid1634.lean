import PlainRows1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t K H A R D S : ZFSet.{u}}

def Points (M b S : ZFSet.{u}) := ZFSet.sep (fun x => ∃ j ∈ M, pair j x ∈ S) b

include B in
theorem tier_points (k : StepBound M K H) (r : Ranked M c) (s : Ranked M b)
    (dm : D ∈ M) (sm : S ∈ M) (u : Tier M c b H D S) :
    AtMost M K (Points M b S) ∧ ∀ i x, pair i x ∈ S → x ∈ Points M b S := by
  have z := tier_size B k r s dm sm u
  have m : Points M b S ∈ M := B.sep s.1 (by internal_def)
  let L := relation S (Points M b S) (fun y x => ∃ i ∈ M, y = pair i x)
  have lm : L ∈ M := B.rel sm m (by internal_def)
  refine ⟨⟨m,B.image_bound k.base sm m lm z.2.2 ?_ ?_⟩,?_⟩
  · intro _ _ _ j l
    obtain ⟨_,_,_,_,rfl⟩ := rel_mem.mp j
    obtain ⟨_,_,_,_,g⟩ := rel_mem.mp l
    exact (pair_inj.mp g).2
  · intro x a
    obtain ⟨_,i,im,h⟩ := mem_sep.mp a
    exact ⟨_,h,rel_mem.mpr ⟨h,a,i,im,rfl⟩⟩
  intro i x h
  have j := pair_mem_prod.mp (u.2.2.1 h)
  exact mem_sep.mpr ⟨j.2,i,B.transitive dm j.1,h⟩

include B in
theorem Levels.bc (v : Levels M l a b c t) : Ranked M b ∧ Ranked M c := by
  have w := (v.steps B).2.2
  exact ⟨w.base.rank w.base.mem (B.idBound w.base.mem),(w.square B).rank w.mem (B.idBound w.mem)⟩

def GridValue (M : ZFSet.{u}) (j : Bool) (S z : ZFSet.{u}) :=
  match j with
  | true => z ∈ S
  | false => z ∉ S ∧ ∃ i ∈ M, ∃ x ∈ M, z = pair i x ∧ ∃ k ∈ M, pair k x ∈ S

def GridMark (M : ZFSet.{u}) (j : Bool) (w z : ZFSet.{u}) :=
  ∃ A ∈ M, ∃ R ∈ M, ∃ D ∈ M, ∃ S ∈ M, Pieces M w A R D S ∧
    (∃ i ∈ M, ∃ x ∈ M, z = pair i x ∧ i ∈ D) ∧ GridValue M j S z

variable {p z Y : ZFSet.{u}} {P : Plain M a b c}

theorem grid_raw {j} (m : GridMark M j (Raw p A R D S) z) :
    (∃ i ∈ M, ∃ x ∈ M, z = pair i x ∧ i ∈ D) ∧ GridValue M j S z := by
  obtain ⟨_,_,_,_,_,_,_,_,q,w⟩ := m
  obtain ⟨rfl,rfl,rfl,rfl⟩ := pieces_of_raw q
  exact w

include B in
theorem grid_width (v : Levels M l a b c t) (sub : Y ⊆ P.full.carrier) (j : Bool) :
    BoundedRows M omega Y (prod c b) (relation Y (prod c b) (GridMark M j)) := by
  intro y a
  obtain ⟨p,A,R,D,S,rfl,h⟩ := to_form P (sub a)
  have k := (v.steps B).1
  have rx := v.bc B
  obtain ⟨m,u⟩ := tier_points B k rx.2 rx.1 h.inner h.thin h.second
  have n : AtMost M omega D := ⟨h.inner,k.reduce B h.inner h.second.2.1⟩
  have r := n.times B m k.base
  refine ⟨_,r.1,?_,r.2,?_⟩
  · intro z t
    obtain ⟨_,x,_,y,rfl⟩ := mem_prod.mp t
    exact pair_mem_prod.mpr ⟨h.second.1 x,(mem_sep.mp y).1⟩
  intro z _ l
  obtain ⟨⟨i,_,x,_,rfl,t⟩,q⟩ := grid_raw (rel_mem.mp l).2.2
  refine pair_mem_prod.mpr ⟨t,?_⟩
  cases j
  · obtain ⟨_,_,_,_,_,w,_,_,e⟩ := q
    obtain ⟨rfl,rfl⟩ := pair_inj.mp w
    exact u _ _ e
  exact u _ _ q


def GridAgrees (D S E T : ZFSet.{u}) := ∀ i ∈ D, i ∈ E → ∀ x,
  (∃ j, pair j x ∈ S) → (∃ j, pair j x ∈ T) → (pair i x ∈ S ↔ pair i x ∈ T)

include B in
theorem grid_tests (v : Levels M l a b c t) (ym : Y ∈ M) (sub : Y ⊆ P.full.carrier) :
    ∃ X F H, Tests M a Y X F H ∧ ∀ p A R D S q C U E T,
      Raw p A R D S ∈ Y → Raw q C U E T ∈ Y →
      Form P p A R D S → Form P q C U E T → ¬ GridAgrees D S E T →
      Dispute X F H (Raw p A R D S) (Raw q C U E T) := by
  have bc := v.bc B
  have rx := Ranked.mul B bc.2 bc.1
  let L := fun j => relation Y (prod c b) (GridMark M j)
  have m (j) : L j ∈ M := by
    apply B.rel ym rx.1
    cases j <;> simp only [GridMark,GridValue,Pieces] <;> internal_def
  have safe (p) (a : p ∈ Y) (z) (_ : z ∈ prod c b) (l : pair p z ∈ L false)
      (n : pair p z ∈ L true) : False := by
    obtain ⟨_,_,_,_,_,rfl,_⟩ := to_form P (sub a)
    exact (grid_raw (rel_mem.mp l).2.2).2.1 (grid_raw (rel_mem.mp n).2.2).2
  obtain ⟨X,F,H,h,d⟩ := flag_tests B (v.steps B).1 ym rx (m false) (m true)
    (grid_width B v sub false) (grid_width B v sub true) safe
  have aux {p A R D S q C U E T i x} (a : Raw p A R D S ∈ Y) (by' : Raw q C U E T ∈ Y)
      (k : Form P p A R D S) (l : Form P q C U E T) (u : i ∈ D) (w : i ∈ E)
      (t : ∃ j, pair j x ∈ T) (e : pair i x ∈ S) (f : pair i x ∉ T) :
      Dispute (prod c b) (L false) (L true) (Raw p A R D S) (Raw q C U E T) := by
    obtain ⟨j,g⟩ := t
    have im := B.transitive k.inner u
    have xt := (pair_mem_prod.mp (k.second.2.2.1 e)).2
    have xm := B.transitive bc.1.1 xt
    have jm := B.transitive l.inner (pair_mem_prod.mp (l.second.2.2.1 g)).1
    have y := pair_mem_prod.mpr ⟨k.second.1 u,xt⟩
    exact ⟨_,y,rel_mem.mpr ⟨a,y,_,k.outer,_,k.top,_,k.inner,_,k.thin,k.pieces B,⟨_,im,_,xm,rfl,u⟩,e⟩,
      rel_mem.mpr ⟨by',y,_,l.outer,_,l.top,_,l.inner,_,l.thin,l.pieces B,⟨_,im,_,xm,rfl,w⟩,
        f,_,im,_,xm,rfl,_,jm,g⟩⟩
  refine ⟨X,F,H,h,?_⟩
  intro p A R D S q C U E T a b k l ne
  apply d _ a _ b
  by_contra w
  apply ne
  intro i u t x f g
  exact ⟨fun e => Classical.byContradiction fun j => w (.inl (aux a b k l u t g e j)),
    fun e => Classical.byContradiction fun j => w (.inr (aux b a l k t u f e j))⟩

end IU1634.Internal
