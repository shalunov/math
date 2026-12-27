import IU225Routing
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

variable {g : Fn M}
theorem Data.induced (h : Data A B F H) (pair : TwoReals M) (e : Assign B H d)
    (p : Perm A g) :
    ∃ f, Perm B f ∧ ∀ x, Has (used M H) x → val M d (g x) = f (val M d x) := by
  have r := h.routes pair e
  let R := fun y z => ∃ x, Has (used M H) x ∧ val M d x = y ∧ val M d (g x) = z
  let f := fun y => pick 0 (R y)
  have coded : Inside f := by
    obtain ⟨c,j⟩ := p.coded.repr
    apply graph_exists; unfold f; apply Num.pick
    unfold R; rw [j]; unfold Has; fd
  have eq (x) (hx : Has (used M H) x) : val M d (g x) = f (val M d x) := by
    symm
    apply pick_spec (p:=R (val M d x)) (show R _ _ from ⟨x,hx,rfl,rfl⟩)
    rintro _ ⟨y,hy,a,rfl⟩
    exact h.sameFibre pair e p hy hx a
  obtain ⟨v,k,l,u⟩ := p.inverse
  refine ⟨f,⟨coded,?_,?_,?_,?_⟩,eq⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := r.onto _ hy
    rw [← eq _ hx]
    exact r.maps _ (h.stable p hx)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := r.onto _ hy
    rw [← eq _ hx]; exact h.sameRow e p hx
  · intro y z hy hz a
    obtain ⟨i,hi,rfl⟩ := r.onto _ hy
    obtain ⟨j,hj,rfl⟩ := r.onto _ hz
    rw [← eq _ hi,← eq _ hj] at a
    have t := h.sameFibre pair e k (h.stable p hi) (h.stable p hj) a
    rwa [l _ (r.sub _ hi),l _ (r.sub _ hj)] at t
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := r.onto _ hy
    have m := h.stable k hx
    exact ⟨_,r.maps _ m,by rw [← eq _ m,u _ (r.sub _ hx)]⟩

/-- Every position has a nonempty head, as proved by the fixed-value
test. Thus the principal residual is the orbit on the empty domain. -/
theorem Data.marked (h : Data A B F H) (pair : TwoReals M) :
    ∃ U K d, Marked A B U K d := by
  obtain ⟨d,e⟩ := h.assign pair
  have r := h.routes pair e
  obtain ⟨K,k⟩ := B.positions
  have old : PrincipalOld B K := by
    refine ⟨M.empty,fun y hy n => (n ((k y).mpr hy)).elim,?_⟩
    exact (always M).mono fun _ _ =>
      ⟨_,perm_id B,fun _ _ => rfl,fun y hy n => (n ((k y).mpr hy)).elim⟩
  refine ⟨used M H,K,d,r.sub,fun y => (k y).mp,fun _ p _ => h.stable p,
    fun x hx => (k _).mpr (r.maps x hx),r.legal,
    fun y hy => r.onto y ((k y).mp hy),fun y hy => r.finite y ((k y).mp hy),?_,old⟩
  intro g p
  obtain ⟨f,v,w⟩ := h.induced pair e p
  exact ⟨f,v,fun y hy n => (n ((k y).mpr hy)).elim,w⟩

theorem extract (support : SingleMap M) (pair : TwoReals M)
    (A B : ListCode M) : PrincipalExtraction A B := by
  intro F f p
  obtain ⟨H,h⟩ := heads support f p
  exact Data.marked ⟨f,p,h⟩ pair

theorem numeric (support : SingleMap M) (pair : TwoReals M) (A B : ListCode M) :
    RKImage A B ↔ ∃ d v, Numeric A B d v :=
  Shuffle.numeric_of_extraction (extract support pair A B)

theorem conditional_numeric (M : Model.{u})
    (s : AD M → SingleMap M) (p : AD M → TwoReals M) : PrintedNumeric M :=
  fun ad => numeric (s ad) (p ad)

theorem conditional_weights (M : Model.{u})
    (s : AD M → SingleMap M) (p : AD M → TwoReals M) : Printed225 M :=
  fun ad A B => (numeric (s ad) (p ad) A B).trans (numeric_iff A B).symm

end IU225.Necessity
