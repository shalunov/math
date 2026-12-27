import LN8111Agreement

/-! Internal sets of actual addresses, without additional members
off the chart. Collect the entire family by internal Replacement. -/
open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8111DC.LN
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}
variable {r : Real M} {q w n : N M} {p : Plays M} {f : Fn M}

variable (B : Basis C)

def indexedSet (P : N M → M.obj → Prop) (i : N M) :=
  Chart.part M C.box (fun z => B.norm z = z ∧ P i z)

theorem indexed_def {P : N M → M.obj → Prop} (d : FamilyD P) (n : Num A i) :
    V A (fun x => indexedSet B P (i x)) := by
  apply V.pick (r:=fun x E => ∀ z, M.mem z E ↔
    M.mem z C.box ∧ B.norm z = z ∧ P (i x) z) (V.const _)
  apply D.all
  let z := V.last A.up
  exact (z.mem (V.last A).up).iff
    ((z.mem (V.const _)).and (((B.normD z).eq z).and (d n.up.up z)))

theorem indexed_spec {P : N M → M.obj → Prop} (d : FamilyD P) (i : N M) (z : M.obj) :
    M.mem z (indexedSet B P i) ↔ M.mem z C.box ∧ B.norm z = z ∧ P i z :=
  Chart.part_spec (((B.normD (V.root M)).eq (V.root M)).and (d (Num.const i) (V.root M))) z

def OnChart (C : Chart M) (E : M.obj) :=
  ∀ z, M.mem z E → ∃ x, z = C.addr x

include B in
theorem collect_sets {P : N M → M.obj → Prop} (d : FamilyD P) :
    ∃ G : M.obj, ExactSeq M G ∧ ∀ i : N M, OnChart C (read M G i.v) ∧
      ∀ t, C.test (read M G i.v) t ↔ P i (C.addr t) := by
  obtain ⟨G,g,e⟩ := exact_seq (f:=indexedSet B P) (indexed_def B d (Num.norm (V.root M)))
  refine ⟨G,g,fun i => ?_⟩
  rw [e]
  constructor
  · intro z m
    obtain ⟨t,h⟩ := B.range z
    exact ⟨t,((indexed_spec B d i z).mp m).2.1.symm.trans h⟩
  intro t
  rw [Chart.test,indexed_spec B d,and_iff_right (C.bound t),and_iff_right (B.fix t)]

def graphRaw (r : Real M) (i : N M) (z : M.obj) :=
  Isolated r (firstObj M z) (lo i) (hi i) ∧
    secondObj M z = (output r (firstObj M z) (lo i) (hi i)).v

theorem graph_family (r : Real M) : FamilyD (graphRaw r) := by
  intro Γ A j a n v
  let p := fstD v
  exact (isolatedD (RV.const r) p n.lo n.hi).and
    ((sndD v).eq (realD (isolatedBranchD (RV.const r) p n.lo n.hi)).v)

theorem graph_test (r : Real M) (i : N M) (t : Triple M) :
    graphRaw r i ((triple M).addr t) ↔ Slot r (lo i) (hi i) t := by
  change graphRaw r i (M.ordered (addr t.1) t.2.v) ↔ _
  rw [graphRaw,fst_pair,snd_pair,Slot]
  exact and_congr_right fun _ => ⟨Real.ext,congrArg Real.v⟩

def domRaw (r : Real M) (i : N M) (z : M.obj) := Isolated r z (lo i) (hi i)
theorem dom_family (r : Real M) : FamilyD (domRaw r) :=
  fun n v => isolatedD (RV.const r) v n.lo n.hi

theorem graph_coded (dc : DC M) (h : Thin r) (i : N M) :
    Coded (tripleBasis M) (fun t => graphRaw r i ((triple M).addr t)) :=
  coded_congr _ (slot_coded dc h (lo i) (hi i)) (graph_test r i)

theorem dom_coded (dc : DC M) (h : Thin r) (i : N M) :
    Coded (playBasis M) (fun p => domRaw r i (addr p)) :=
  extract _ dc (domain_borel h (lo i) (hi i))

end IU8111DC.LN
