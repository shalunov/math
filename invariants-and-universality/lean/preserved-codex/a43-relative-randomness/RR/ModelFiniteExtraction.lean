import RR.ModelLongGrid
import RR.ModelPositiveMass

/-! Finite consequences of the literal extraction contract. A failure
forces an excess increment at one common output horizon on every
refinement, for every almost-everywhere defined selector. The record and
the two enumeration reductions are the ones in ModelContract. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Consumer
universe u
variable {M : Model.{u}}
open Classical Computes Listing Chart
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {B b U R H L E D : Real M} {g a : Real M → Real M} {p q : Op M} {k : N M}

theorem expensive_grid
    (v : ∀ x, ¬AllOpen D x → Names B q x) (d : Small D)
    (e : ∀ x, ¬AllOpen E x → ¬AllOpen D x)
    (z : ∀ x, ¬AllOpen E x → TLe (name B q x) (g x))
    (s : ¬Thin (fun x => ¬AllOpen E x ∧ Recovers g R x) k)
    (bad : ¬∃ x r, ¬AllOpen E x ∧ TLe r (g x) ∧ MartinLof (name B q x) r)
    (u : Small L) (y : ∀ x, ¬AllOpen L x → Single p R x) :
    ∃ n, S (S k) ≤ n ∧ PersistentStep B R q p (S (S k)) n := by
  let l := S (S k)
  obtain ⟨T,h,t⟩ := timed_code B R q p l
  have f : ∀ x, ¬AllOpen D x → readings q B x = Listing.graph (name B q x) :=
    fun x w => (name_reads (v _ w)).1
  have w : ∃ n, pow n < stretch (charge T (ev l) n) (S k) := by
    apply Classical.byContradiction
    intro a
    exact bad (from_finite_counts (a:=name B q)
      (fun x i => (name_reads (v x (e x i))).2.2) z s (fun x i => f x (e x i))
      (outside_small u y _) (h (ev l)) (fun n => (total _ _).resolve_right (fun b => a ⟨n,b⟩)))
  obtain ⟨n,m⟩ := w
  have b := budget_everywhere d f
  have c := consistency u y
  have a := (grid_obstruction b c (t _ _) m).1
  exact ⟨n,a,persistent b c a (fun x w => (t _ _ x w).2) m⟩

/-- A forward use of the count estimate. On every proposed output
horizon, one sufficiently fine grid satisfying the incremental budget
suffices. The selector need only be single-valued outside L. -/
theorem from_grid
    (v : ∀ x, ¬AllOpen D x → Names B q x) (d : Small D)
    (e : ∀ x, ¬AllOpen E x → ¬AllOpen D x)
    (z : ∀ x, ¬AllOpen E x → TLe (name B q x) (g x))
    (s : ¬Thin (fun x => ¬AllOpen E x ∧ Recovers g R x) k)
    (u : Small L) (y : ∀ x, ¬AllOpen L x → Single p R x)
    (grid : ∀ n, S (S k) ≤ n → ∃ m a f, Inside f ∧ Lists (Level (plus n a)) (pow (plus n a)) f ∧
      ∀ i, S (S k) ≤ i → i < n →
        let F := average B R q p f (ev (S (S k))) (plus n m) (plus n a)
        stretch (F (S i)) (S i) ≤ plus (stretch (F i) (S i)) (pow (plus (plus n a) (plus n m)))) :
    ∃ x r, ¬AllOpen E x ∧ TLe r (g x) ∧ MartinLof (name B q x) r := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨n,m,w⟩ := expensive_grid v d e z s bad u y
  obtain ⟨r,a,f,h,t,b⟩ := grid n m
  obtain ⟨i,l,j,c⟩ := w r a f h t
  exact nlt (b i l j) c

/-- Uniformly for *every* internal table of fair open laws. The left
disjunct is exactly the requested output. The right disjunct displays
the finite obstruction still to be excluded by the choice of table. -/
theorem finite_extraction (b U : Real M) :
    let B := law b U
    let q := reader M
    let a := name B q
    ∃ D, Field (fun x => (a x).v) ∧ Small D ∧
      (∀ x, ¬AllOpen D x → TLe b (a x) ∧ TLe x (a x)) ∧
      (∀ x y, ¬AllOpen D x → ¬AllOpen D y → degree x = degree y → degree (a x) = degree (a y)) ∧
      (∀ x, Budget (readings (pull q) B x)) ∧
      ∀ (g : Real M → Real M) (E R : Real M), Field (fun x => (g x).v) → Small E →
        (∀ x, ¬AllOpen E x → ¬AllOpen D x) →
        (∀ x, ¬AllOpen E x → TLe (a x) (g x) ∧ ¬TLe (g x) (a x)) →
        Positive (fun x => ¬AllOpen E x ∧ Recovers g R x) →
        (∃ x r, ¬AllOpen E x ∧ TLe r (g x) ∧ MartinLof (a x) r) ∨
        (¬Below R B ∧ ∃ k, ¬Thin (fun x => ¬AllOpen E x ∧ Recovers g R x) k ∧
          ∀ (p : Op M) (L : Real M), Small L →
            (∀ x, ¬AllOpen L x → Single (focus p) R x) →
            ∃ n, S (S k) ≤ n ∧ PersistentStep B R q (focus p) (S (S k)) n) := by
  obtain ⟨D,d,v⟩ := law_names b U
  have h := name_domain (base_below b U) v
  have z := budget_everywhere (a:=name (law b U) (reader M)) d
    (fun x w => (name_reads (v x w)).1)
  refine ⟨D,name_field _ _,d,h.1,h.2,z,?_⟩
  intro g E R _ _ e t s
  apply Classical.or_iff_not_imp_left.mpr
  intro bad
  refine ⟨higher_record v e t s,?_⟩
  obtain ⟨k,w⟩ := s
  exact ⟨k,w,fun _ _ u y => expensive_grid v d e (fun x l => (t x l).1) w bad u y⟩

/-- No choice of a recovered output or record precedes the input name.
This implication starts from the negation of the imported proposition. -/
theorem extraction_failure (bad : ¬Extraction.{u}) :
    ∃ M : Model.{u}, AD M ∧ DC M ∧ ∃ b : Real M, ∀ U : Real M,
      let B := law b U
      let q := reader M
      let a := name B q
      ∃ D, Small D ∧ (∀ x, Budget (readings (pull q) B x)) ∧
        ∃ (g : Real M → Real M) (E R : Real M), Field (fun x => (g x).v) ∧ Small E ∧
          (∀ x, ¬AllOpen E x → ¬AllOpen D x) ∧
          (∀ x, ¬AllOpen E x → TLe (a x) (g x) ∧ ¬TLe (g x) (a x)) ∧
          ¬Below R B ∧ ∃ k, ¬Thin (fun x => ¬AllOpen E x ∧ Recovers g R x) k ∧
            ∀ (p : Op M) (L : Real M), Small L →
              (∀ x, ¬AllOpen L x → Single (focus p) R x) →
              ∃ n, S (S k) ≤ n ∧ PersistentStep B R q (focus p) (S (S k)) n := by
  unfold Extraction at bad
  obtain ⟨M,z⟩ := Classical.not_forall.mp bad
  obtain ⟨ad,z⟩ := Classical.not_imp.mp z
  obtain ⟨dc,z⟩ := Classical.not_imp.mp z
  obtain ⟨b,w⟩ := Classical.not_forall.mp z
  refine ⟨M,ad,dc,b,fun U => ?_⟩
  obtain ⟨D,h,d,t,f,v,q⟩ := finite_extraction b U
  refine ⟨D,d,v,?_⟩
  apply Classical.byContradiction
  intro none
  apply w
  refine ⟨_,D,h,d,t,f,?_⟩
  intro g E R a l i j y
  exact (q g E R a l i j y).resolve_right (fun x => none ⟨g,E,R,a,l,i,j,x⟩)

end RR.Internal.Consumer
