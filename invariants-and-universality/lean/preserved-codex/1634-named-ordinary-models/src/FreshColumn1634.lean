import ColumnIndex1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {V σ a b F : ZFSet.{u}} {P Q R : InternalForcing M}
    (J : IsProduct P Q R) (w : IsCohen M V omega Q) {G : Set R.Conditions}

include B J w in
theorem nonsensitive_row (d : ClosedIn P) (v : Ranked M V) (r : Ranked M Q.carrier)
    (g : Generic R G) (sm : σ ∈ M) (sn : HereditaryName R σ)
    (s : StepBound M a b) (n : NoCollapse R G b) (fm : F ∈ M)
    (f : Injects (prod b a) V F) :
    ∃ i ∈ b, ∀ j ∈ a, ∀ z, pair (pair i j) z ∈ F → ¬ DiffersAt R G σ j z := by
  have inc := stock_in_extension R g B.axioms.basic
  have u := generic_space B.axioms g
  have a' := s.base
  have am := a'.mem
  obtain ⟨D,dm,k⟩ := sensitivity B J w v.1 g sm sn am
  obtain ⟨Y,⟨ym,K,km,o,e,em,e'⟩,un,c⟩ := cover_catalog B v
  obtain ⟨L,lm,h,m⟩ := column_choice u (inc v.1) (inc am) (inc B.nat) dm (inc ym)
    (inc km) o.1.1 ⟨e,inc em,e'⟩ (by
      intro j t
      obtain ⟨X,x,z,t'⟩ := slice_small B J w d v r g sm sn am t
      obtain ⟨A,y,z'⟩ := c _ x z
      exact ⟨_,y,fun i l p => z' i (t' i l ((k _ t _ l).mp p))⟩)
  obtain ⟨p,pm,q⟩ := a'.mul B am B.nat (B.idBound am) (a'.omega_le B)
  obtain ⟨A,l,small,j⟩ := column_index u (inc v.1) (inc am) (inc B.nat) dm (inc ym)
    lm h un m a'.inf.1.1 ⟨_,inc pm,q⟩
  by_contra bad
  push Not at bad
  let T := relation b A (fun i z => ∃ j ∈ a, pair (pair i j) z ∈ F)
  have t := two (inc am) (inc fm)
  have t' := (t.cons l).cons (inc s.mem)
  have tm : T ∈ extension R G := relation_mem u (inc s.mem) l t
    (Test.someIn u (parameter t' 2).up.up
      (markTest u Slot.new.up.up Slot.new Slot.new.up (parameter t' 3).up.up.up))
  have x : Below (extension R G) b a := by
    apply least_index u (inc s.mem) l (inc am) a'.inf.1.1 small tm
    · intro i y
      obtain ⟨z,hz,x,a,b⟩ := bad i y
      have e := (pair_mem_prod.mp (f.1.1 a)).2
      have b' := j _ hz _ e ((k _ hz _ e).mpr b)
      exact ⟨_,b',rel_mem.mpr ⟨y,b',_,hz,a⟩⟩
    intro i i' x r t
    obtain ⟨_,_,_,_,b⟩ := rel_mem.mp r
    obtain ⟨_,_,_,_,c⟩ := rel_mem.mp t
    exact (pair_inj.mp (f.2 _ _ _ b c)).1
  obtain ⟨y,ym,i⟩ := x
  obtain ⟨τ,tm,tn,rfl⟩ := (mem_extension R G _).mp ym
  exact n _ s.next.1 _ tm tn i


include B in
theorem skip_row_set (s : StepBound M omega a) (bm : b ∈ M)
    (fm : F ∈ M) (f : Injects (prod b a) V F)
    {i A} (ib : i ∈ b) (u : AtMost M omega A) :
    ∃ j ∈ a, ∃ z, pair (pair i j) z ∈ F ∧ z ∉ A := by
  by_contra bad
  have im := B.transitive bm ib
  let E := relation a A (fun j z => ∃ x ∈ M, x = pair i j ∧ pair x z ∈ F)
  have em : E ∈ M := B.rel s.mem u.1 (by internal_def)
  apply s.next.2.1.2 _ s.next.1
  refine B.compose s.mem B.nat ⟨E,em,⟨fun _ h => (mem_sep.mp h).1,?_⟩,?_⟩ u.2
  · intro j l
    obtain ⟨z,k,_⟩ := f.1.2 _ (pair_mem_prod.mpr ⟨ib,l⟩)
    have e : z ∈ A := Classical.byContradiction fun h => bad ⟨j,l,z,k,h⟩
    refine ⟨z,rel_mem.mpr ⟨l,e,_,B.space.pairing im (B.transitive s.mem l),rfl,k⟩,?_⟩
    intro z' t
    obtain ⟨_,_,_,_,rfl,q⟩ := rel_mem.mp t
    exact func_single f.1 q k
  intro j j' z t t'
  obtain ⟨_,_,_,_,rfl,q⟩ := rel_mem.mp t
  obtain ⟨_,_,_,_,rfl,q'⟩ := rel_mem.mp t'
  exact (pair_inj.mp (f.2 _ _ _ q q')).2

include B J w in
theorem flip_inputs (d : ClosedIn P) (v : Ranked M V) (r : Ranked M Q.carrier)
    (g : Generic R G) (sm : σ ∈ M) (sn : HereditaryName R σ)
    {τ A} (tm : τ ∈ M) (tn : HereditaryName R τ)
    (s : StepBound M a b) (h : StepBound M omega a) (n : NoCollapse R G b)
    (fm : F ∈ M) (f : Injects (prod b a) V F) (u : AtMost M omega A) :
    ∃ i ∈ b, ∃ j ∈ a, ∃ z, pair (pair i j) z ∈ F ∧ z ∉ A ∧
      ¬ DiffersAt R G σ j z ∧ ¬ DiffersAt R G τ i z := by
  obtain ⟨i,t,k⟩ := nonsensitive_row B J w d v r g sm sn s n fm f
  obtain ⟨X,m,_,e⟩ := slice_small B J w d v r g tm tn s.mem t
  obtain ⟨j,p,z,q,y⟩ := skip_row_set B h s.mem fm f t (u.sum B m B.omega_square)
  have b' := not_or.mp (mt mem_union.mpr y)
  exact ⟨_,t,_,p,_,q,b'.1,k _ p _ q,fun l => b'.2 (e _ (pair_mem_prod.mp (f.1.1 q)).2 l)⟩

end IU1634.Internal
