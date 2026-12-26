import IU862NativeRawCover

/-! Graph-coded finite clopen hulls of a genuine closed subset of the
internal countable product of Cantor rows. -/
open IU16410 IU823FO IU821FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2700000
set_option maxRecDepth 4500

def RawSpace (M : Model.{u}) (I : M.obj) := MapSpace M I (C M)

theorem rawSpace_spec (I r : M.obj) :
    M.mem r (RawSpace M I) ↔ Maps M I (C M) r := mapSpace_spec _ _ _

def GridAgree (M : Model.{u}) (k : N M) (r s : M.obj) :=
  ∀ i j : N M, i < k → j < k →
    bit (view M (read M r i.v)) j = bit (view M (read M s i.v)) j

theorem grid_refl (k : N M) (r : M.obj) : GridAgree M k r r := fun _ _ _ _ => rfl

theorem grid_symm {k : N M} {r s : M.obj} (h : GridAgree M k r s) : GridAgree M k s r :=
  fun i j a b => (h i j a b).symm

theorem grid_trans {k : N M} {r s t : M.obj}
    (h : GridAgree M k r s) (p : GridAgree M k s t) : GridAgree M k r t :=
  fun i j a b => (h i j a b).trans (p i j a b)

theorem grid_lower {m n : N M} (h : m ≤ n) {r s : M.obj} (g : GridAgree M n r s) :
    GridAgree M m r s := fun i j a b => g i j (tll a h) (tll b h)

variable {Γ : Type u} {A : Ctx M Γ}

theorem dGrid {k : Γ → N M} {r s : Γ → M.obj}
    (dk : Num A k) (dr : V A r) (ds : V A s) :
    D A (fun t => GridAgree M (k t) (r t) (s t)) := by
  apply D.allN
  apply D.allN
  let i := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  apply D.imp (i.lt dk.up.up)
  apply D.imp (j.lt dk.up.up)
  exact ((RV.view (dr.up.up.rd i.v)).bit.call j).eq ((RV.view (ds.up.up.rd i.v)).bit.call j)

def GridHull (M : Model.{u}) (K : M.obj) (k : N M) :=
  collect M fun r => M.mem r (RawSpace M M.omega) ∧
    ∃ s, M.mem s K ∧ GridAgree M k r s

theorem gridHull_spec (K : M.obj) (k : N M) (r : M.obj) :
    M.mem r (GridHull M K k) ↔ M.mem r (RawSpace M M.omega) ∧
      ∃ s, M.mem s K ∧ GridAgree M k r s := by
  apply collect_spec
  apply sep (RawSpace M M.omega)
  apply D.ex
  exact ((V.last _).mem (V.const K)).and
    (dGrid (Num.const k) (V.root M).up (V.last _))

theorem vGridHull (K : M.obj) {k : Γ → N M} (dk : Num A k) :
    V A (fun a => GridHull M K (k a)) := by
  apply V.spec (r:=fun a S => ∀ r, M.mem r S ↔ M.mem r (RawSpace M M.omega) ∧
    ∃ s, M.mem s K ∧ GridAgree M (k a) r s)
  · apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    apply D.and ((V.last _).mem (V.const _))
    apply D.ex
    exact ((V.last _).mem (V.const K)).and
      (dGrid dk.up.up.up (V.last A.up).up (V.last _))
  · exact fun a S => ⟨fun h => M.ext _ _ fun z => (h z).trans (gridHull_spec K _ _).symm,
      by rintro rfl; exact gridHull_spec K _⟩

def GridDecided (M : Model.{u}) (E : M.obj) (k : N M) :=
  M.sub E (RawSpace M M.omega) ∧
    ∀ r s, M.mem r (RawSpace M M.omega) → M.mem s (RawSpace M M.omega) →
      GridAgree M k r s → (M.mem r E ↔ M.mem s E)

theorem gridHull_gridDecided (K : M.obj) (k : N M) : GridDecided M (GridHull M K k) k := by
  refine ⟨fun _ h => ((gridHull_spec K _ _).mp h).1,?_⟩
  intro r s hr hs e
  rw [gridHull_spec,gridHull_spec,and_iff_right hr,and_iff_right hs]
  exact ⟨fun ⟨t,k,g⟩ => ⟨t,k,grid_trans (grid_symm e) g⟩,
    fun ⟨t,k,g⟩ => ⟨t,k,grid_trans e g⟩⟩

theorem gridHull_decreasing (K : M.obj) {m n : N M} (h : m ≤ n) :
    M.sub (GridHull M K n) (GridHull M K m) := by
  intro r g
  obtain ⟨hr,t,ht,gt⟩ := (gridHull_spec K _ _).mp g
  exact (gridHull_spec K _ _).mpr ⟨hr,t,ht,grid_lower h gt⟩

theorem bounded_rows_cylinder_transfer {r s words : M.obj} {n k : N M}
    (hn : n ≤ k) (bound : ∀ i : N M, i < n → lo (val M words i) ≤ k)
    (e : GridAgree M k r s) (h : InRowCylinder M r n words) :
    InRowCylinder M s n words := by
  intro i a j b
  exact (e _ _ (tll a hn) (tll b (bound i a))).symm.trans (h i a j b)

theorem rows_cylinder_gridBound (n : N M) (words : M.obj) :
    ∃ k, n ≤ k ∧ ∀ i : N M, i < n → lo (val M words i) ≤ k := by
  let f := fun i : N M => lo (val M words i)
  have d : Inside f := graph_exists ((Num.val (V.const words) (Num.norm (V.root M))).lo)
  obtain ⟨j,h⟩ := finite_bound d n
  exact ⟨plus n j,leP _ _,fun i hi => ll (h i hi) (leQ _ _)⟩

/-- Actual row-compact negative code implies that all finite
clopen envelopes intersect in exactly the closed set. -/
theorem gridHull_intersection {K O : M.obj} (coded : CodedClosedRows M K O)
    (raw : M.sub K (RawSpace M M.omega)) (r : M.obj) :
    M.mem r K ↔ ∀ k : N M, M.mem r (GridHull M K k) := by
  constructor
  · exact fun h k => (gridHull_spec K k r).mpr ⟨raw _ h,r,h,grid_refl k r⟩
  · intro each
    apply Classical.byContradiction
    intro no
    have rr := (rawSpace_spec _ _).mp ((gridHull_spec K 0 _).mp (each 0)).1
    obtain ⟨n,words,mark,h⟩ := (coded r rr).mp no
    obtain ⟨k,hn,hk⟩ := rows_cylinder_gridBound n words
    obtain ⟨_,s,hs,e⟩ := (gridHull_spec K k r).mp (each k)
    have forbidden := (coded s ((rawSpace_spec _ _).mp (raw _ hs))).mpr
      ⟨n,words,mark,bounded_rows_cylinder_transfer hn hk e h⟩
    exact forbidden hs

def GridHullBank (M : Model.{u}) (K : M.obj) :=
  InternalGraph M M.omega (fun i => GridHull M K (asN M i))

theorem gridHullBank_read (K : M.obj) (k : N M) :
    read M (GridHullBank M K) k.v = GridHull M K k := by
  have g : GraphOn M M.omega (GridHullBank M K) (fun i => GridHull M K (asN M i)) :=
    internal_graph_spec (vGridHull K (Num.norm (V.root M)))
  rw [at_read g k.ok,asN_v]

end IU862.Native.Iteration.Raw
end
