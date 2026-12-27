import IU225FullBoth
import IU225Wiring

open IU16410 IU823FO Classical
noncomputable section
namespace IU225.ReindexFull
open IU225 IU225.Shuffle
universe u
variable {M : Model.{u}} {A : ListCode M} {g : Fn M}
set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 6200

/-- The target tape carries exactly a block-preserving relabeling of
    the source's native sampled rows. Nothing is required of padding. -/
def RowReindex (A : ListCode M) (g : Fn M) (r s : Real M) :=
  ∀ i, A.Pos i → IU225.row r i = IU225.row s (g i)

theorem reindex_wire (p : Perm A g) :
    ∃ w, Inject M w ∧ ∀ r s, Reads w r s → RowReindex A g r s := by
  let R := fun u v => ∃ (i n : N M), A.Pos i ∧ u = cp (g i) n ∧ v = cp i n
  have d : D (base M).up (fun t => R (asN M t.1) (asN M t.2)) := by
    obtain ⟨q,h⟩ := p.coded.repr
    unfold R; rw [h]
    repeat' first | with_reducible apply posD | fo4
  have fn (u v w : N M) (h : R u v) (k : R u w) : v = w := by
    obtain ⟨i,n,hi,rfl,rfl⟩ := h
    obtain ⟨j,m,hj,e,rfl⟩ := k
    obtain ⟨a,rfl⟩ := cp_inj e
    rw [p.inj _ _ hi hj a]
  have inj (u v w : N M) (h : R u w) (k : R v w) : u = v := by
    obtain ⟨i,n,_,rfl,rfl⟩ := h
    obtain ⟨j,m,_,rfl,e⟩ := k
    obtain ⟨rfl,rfl⟩ := cp_inj e
    rfl
  have off (u v n : N M) (h : R u v) : v ≠ cp (spare A) n := by
    obtain ⟨i,j,hi,_,rfl⟩ := h
    exact fun e => spare_out A ((cp_inj e).1 ▸ hi)
  obtain ⟨w,k,e⟩ := extendWire R (spare A) d fn inj off
  refine ⟨w,k,?_⟩
  intro r s h i hi
  apply Real.by_bit
  intro n
  unfold bit
  have t := h (cp (g i) n)
  rw [e _ _ ⟨i,n,hi,rfl,rfl⟩] at t
  unfold Has at t
  rw [row_spec,row_spec,t]

/-- Conull pullback along each actual internal source permutation.
    This is proved for the original Full law, not assumed via ambient
    symmetry and not intersected over the permutation group. -/
theorem full_reindex (p : Perm A g) {P : Real M → Prop} (h : Full P) :
    Full (fun r => ∃ s, RowReindex A g r s ∧ P s) := by
  obtain ⟨w,k,wire⟩ := reindex_wire p
  exact transfer k (fun r s z v => ⟨s,wire _ _ z,v⟩) h

theorem full_pair_for_perm (p : Perm A g) {P : Real M → Prop} (h : Full P) :
    Full (fun r => P r ∧ ∃ s, RowReindex A g r s ∧ P s) :=
  IU225.FullBoth.full_both h (full_reindex p h)

theorem reindex_draw (p : Perm A g) {r s : Real M} {a b : M.obj}
    (z : RowReindex A g r s) (u : Draw A r a) (v : Draw A s b) :
    Align A a b := by
  refine ⟨g,p,fun i hi => ?_⟩
  rw [u.2 _ hi,v.2 _ (p.maps _ hi)]
  unfold sample
  rw [p.same _ hi,z _ hi]

end IU225.ReindexFull
