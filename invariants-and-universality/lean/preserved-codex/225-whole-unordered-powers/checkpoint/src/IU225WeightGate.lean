import IU225Residual
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

open IU225.AEToFull

/-- Every frozen section is enumerated by the original internal block
ordinal. Equality of entries is allowed off the typical set. -/
theorem slice_length {Q r : M.obj} (h : BlockSlice A B F q i r Q)
    (hq : Has B.dom q) (x : Real M) :
    ∃ g, IU222FO.RunsThrough M (read M Q (degree x)) g (B.len q) := by
  obtain ⟨⟨b,v⟩,u⟩ := h x
  obtain ⟨g,w⟩ := seq_exists M (f:=fun j => get b (cp q j)) (by wfo)
  refine ⟨g,fun z => (u b v z).trans ?_⟩
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨k,e⟩ := rowIndex hy
    exact ⟨_,k,by rw [w,e]⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨_,⟨(B.pos_pair q j).mpr ⟨hq,hj⟩,lo_cp q j⟩,(w j).symm⟩

/-- The remaining one-row test on the very same native tape. -/
def NativeEscape (M : Model.{u}) (Q : M.obj) (u : Real M) :=
  Full (fun t => ∃ x : Real M, M.mem (degree x) (read M Q (degree (join u t))) ∧
    ¬ TLe (join u t) x ∧
    Full (fun z => ¬ M.mem (degree x) (read M Q (degree (join u z)))))

theorem escape_native {j Q : M.obj} {u : Real M}
    (h : IU222FO.Typical M (IU222FO.single M j) (Chart.Escapes M Q u j)) :
    NativeEscape M Q u := by
  apply singleton_typical_to_full j
  apply h.imp
  rintro t _ ⟨x,hx,no,miss⟩
  refine ⟨x,hx,no,singleton_typical_to_full j ?_⟩
  exact miss.subset fun _ _ e => byContradiction e

theorem obstruction_section (ad : AD M) (o : Obstruction A B F q i) :
    ∃ r Q, IU222FO.Rows M (IU222FO.erase M (nativeSites A) i.v) r ∧
      IU222FO.unary M Q ∧ BlockSlice A B F q i r Q ∧
      NativeEscape M Q (A.baseAt (lo i)) ∧ ¬IU222FO.FiniteSlices M := by
  have c : IU222FO.CountableIn M (nativeSites A) := ⟨nativeNumbering A,native_numbered A⟩
  have z := IU222FO.countable_sub c (IU222FO.retained
    (i:=i.v) (IU222FO.diff_spec M (nativeSites A) (IU222FO.single M i.v)))
  obtain ⟨r,w,Q,v,g,h⟩ := IU222FO.realize (IU222FO.fair_facts_of_ad M ad) z o.2
  refine ⟨r,Q,w,v,g,escape_native h,?_⟩
  exact fun s => Chart.refutes_slice ad h (s Q v _ _)

/-- No producer assumptions. In the exceptional case failure concerns
a single actual source position and one actual target block. -/
theorem extraction_alternative (ad : AD M) (f : Arrow A B F) (p : Pushes A B F) :
    (∃ U d, Match A B U d) ∨
      ∃ q i, Has B.dom q ∧ A.Pos i ∧ Obstruction A B F q i := by
  rcases match_or_blank ad f p with h|⟨q,hq,k⟩
  · exact .inl h
  obtain ⟨i,hi,w⟩ := blank_obstruction ad f p hq k
  exact .inr ⟨q,i,hq,hi,w⟩

theorem matching_weights (A B : ListCode M) :
    (∃ U d, Match A B U d) ↔ ∃ w, Weights A B w :=
  ⟨fun ⟨_,_,m⟩ => m.extract,fun ⟨_,w⟩ => w.allocate⟩

theorem match_of_single (ad : AD M) (s : SingleMap M) (A B : ListCode M) :
    RKImage A B ↔ ∃ U d, Match A B U d :=
  ((numeric s (nativeTwoReals ad) A B).trans
    (numeric_iff A B).symm).trans (matching_weights A B).symm

/-- Any failure on the literal endpoint has the indicated concrete
counterexample for every graph witnessing the RK reduction. -/
theorem failure_witness (ad : AD M) (f : Arrow A B F) (p : Pushes A B F)
    (no : ¬ ∃ w, Weights A B w) :
    ¬ SingleMap M ∧ ¬ IU222FO.Unordered M ∧
    ∃ (q i : N M) (r Q : M.obj), Has B.dom q ∧ A.Pos i ∧
      Obstruction A B F q i ∧ IU222FO.Rows M (IU222FO.erase M (nativeSites A) i.v) r ∧
      IU222FO.unary M Q ∧ BlockSlice A B F q i r Q ∧
      (∀ x : Real M, ∃ g, IU222FO.RunsThrough M (read M Q (degree x)) g (B.len q)) ∧
      NativeEscape M Q (A.baseAt (lo i)) ∧ ¬ IU222FO.FiniteSlices M := by
  have n : ¬ ∃ U d, Match A B U d := fun t => no ((matching_weights A B).mp t)
  have k : ¬ SingleMap M := fun s => n ((match_of_single ad s A B).mp ⟨F,f,p⟩)
  obtain ⟨q,i,hq,hi,o⟩ := (extraction_alternative ad f p).resolve_left n
  obtain ⟨r,Q,w,v,g,t,b⟩ := obstruction_section ad o
  exact ⟨k,fun s => k (single_of_unordered ad s),q,i,r,Q,hq,hi,o,w,v,g,slice_length g hq,t,b⟩

/-- The two printed presentations on their unaltered original heads.
This assembly is conditional on the independent support producer. -/
theorem from_projection (M : Model.{u}) (s : AD M → SingleMap M) :
    Printed225 M ∧ PrintedNumeric M :=
  ⟨conditional_weights M s nativeTwoReals,conditional_numeric M s nativeTwoReals⟩

theorem from_unordered (M : Model.{u}) (s : AD M → IU222FO.Unordered M) :
    Printed225 M ∧ PrintedNumeric M :=
  from_projection M (fun ad => single_of_unordered ad (s ad))

theorem from_slices (M : Model.{u}) (s : AD M → IU222FO.FiniteSlices M) :
    Printed225 M ∧ PrintedNumeric M :=
  from_projection M (fun ad => single_of_finite_slices ad (s ad))

end IU225.Necessity
