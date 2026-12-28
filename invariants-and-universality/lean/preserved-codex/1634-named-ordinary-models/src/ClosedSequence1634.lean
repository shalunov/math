import PieceEnumeration1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (U : Space M) {X Y Z W D A B E P G K F S H I L R J Q V T C O a b c n i j k m x y z w : ZFSet.{u}}

include U in
theorem read_sections (wm : omega ∈ M) (xm : X ∈ M) (em : E ∈ M) (h : Pow M X Z) :
    ∃ S ∈ M, IsFunc omega Z S ∧ ∀ i A, pair i A ∈ S → ∀ z ∈ X, (z ∈ A ↔ pair i z ∈ E) := by
  let S := relation omega Z (fun i A => ∀ z ∈ X, (z ∈ A ↔ pair i z ∈ E))
  have w := two xm em
  have v := (w.cons h.1).cons wm
  have sm : S ∈ M := relation_mem U wm h.1 w (by space_def U v)
  refine ⟨S,sm,⟨fun _ m => (mem_sep.mp m).1,?_⟩,fun _ _ j => (rel_mem.mp j).2.2⟩
  intro i j
  let A := ZFSet.sep (fun z => pair i z ∈ E) X
  have d := two (U.down wm j) em
  have m : A ∈ M := coded U xm d (by space_def U d)
  refine ⟨A,rel_mem.mpr ⟨j,(h.2 _).mpr ⟨m,fun _ t => (mem_sep.mp t).1⟩,
    fun _ t => mem_sep.trans (and_iff_right t)⟩,?_⟩
  intro B t
  obtain ⟨_,b,k⟩ := rel_mem.mp t
  apply ZFSet.ext
  intro z
  exact ⟨fun n => have r := ((h.2 _).mp b).2 n; mem_sep.mpr ⟨r,(k _ r).mp n⟩,
    fun n => (k _ (mem_sep.mp n).1).mpr (mem_sep.mp n).2⟩

theorem empty_closed (k : ∀ x ∈ Y, ∀ y ∈ Y, pair x y ∉ A) : ClosedSquare Y A := by
  let _ : TopologicalSpace ↥Y := realTop Y
  have eq : {p : ↥Y × ↥Y | pair p.1.val p.2.val ∈ A} = ∅ :=
    Set.eq_empty_of_forall_notMem (fun p => k _ p.1.property _ p.2.property)
  unfold ClosedSquare
  rw [eq]
  exact isClosed_empty

def InternalFSigma (M Y D : ZFSet.{u}) :=
  ∃ Z, Pow M (prod Y Y) Z ∧ ∀ n ∈ omega, ∃ S ∈ M, IsFunc omega Z S ∧
    (∀ m A, pair m A ∈ S → ClosedSquare Y A) ∧
    ∀ x ∈ Y, ∀ y ∈ Y, ∀ t, pair (pair x y) t ∈ D →
      (n ∈ t ↔ ∃ m ∈ omega, ∃ A ∈ Z, pair m A ∈ S ∧ pair x y ∈ A)

include U in
theorem internal_fsigma (wm : omega ∈ M) (dm : digits.{u} ∈ M) (y' : Pow M omega Y)
    (h : SigmaCertificate M Y D) : InternalFSigma M Y D := by
  obtain ⟨W,w,V,v,s,f,t⟩ := h
  have ym := U.prod y'.1 y'.1
  obtain ⟨Z,q⟩ := U.power ym
  obtain ⟨L,l,e⟩ := slices_map U wm y' v
  have b := matrix_pieces U wm dm y'.1 w
  refine ⟨Z,q,?_⟩
  intro n r
  obtain ⟨S,m,g,k⟩ := read_sections U wm ym (section_book_in U wm (U.down wm r) y'.1 v l b) q
  have read {u A x y} (a : pair u A ∈ S) (i : x ∈ Y) (j : y ∈ Y) :=
    (k _ _ a _ (pair_mem_prod.mpr ⟨i,j⟩)).trans (section_book_iff U wm y' e r
      (pair_mem_prod.mp (g.1 a)).1 i j)
  refine ⟨_,m,g,?_,?_⟩
  · intro u A a
    by_cases z : ∃ i ∈ omega, ∃ j ∈ omega, ∃ k ∈ omega, pair (pair (pair i j) k) u ∈ V
    · obtain ⟨i,h,j,o,k,p,b⟩ := z
      refine closed_section U wm y' v f s (pair_mem_prod.mpr ⟨r,h⟩) (j := j) (k := k) ?_
      intro x l y q
      refine (read a l q).trans ⟨?_,fun t => ⟨_,h,_,o,_,p,b,t⟩⟩
      rintro ⟨_,_,_,_,_,_,c,e⟩
      obtain ⟨y,rfl⟩ := pair_inj.mp (f.2 _ _ _ b c)
      obtain ⟨rfl,rfl⟩ := pair_inj.mp y
      exact e
    apply empty_closed
    intro x i y j m
    obtain ⟨_,u,_,w,_,r,t,_⟩ := (read a i j).mp m
    exact z ⟨_,u,_,w,_,r,t⟩
  intro x i y j z a
  rw [t _ i _ j _ a _ r]
  constructor
  · rintro ⟨_,d,_,h,_,o,b⟩
    obtain ⟨u,l,_⟩ := f.1.2 _ (pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨d,h⟩,o⟩)
    have e := (pair_mem_prod.mp (f.1.1 l)).2
    obtain ⟨A,g',_⟩ := g.2 _ e
    exact ⟨_,e,_,(pair_mem_prod.mp (g.1 g')).2,g',(read g' i j).mpr ⟨_,d,_,h,_,o,l,b⟩⟩
  rintro ⟨_,_,_,_,l,b⟩
  obtain ⟨_,d,_,h,_,o,_,a⟩ := (read l i j).mp b
  exact ⟨_,d,_,h,_,o,a⟩

end IU1634.Internal
