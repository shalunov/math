import LN8111Graphs

/-! Simultaneous internal codes and the unique evaluation graphs of
their trees. The root test is compared on the literal chart. -/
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

/-- K lists actual subsets of omega and H lists their evaluation objects.
K and H contain precisely the indexed ordered pairs. -/
def CodeBook (G K H : M.obj) :=
  ExactSeq M K ∧ ExactSeq M H ∧
  ∀ i : N M, M.sub (read M K i.v) M.omega ∧
    Well (view M (read M K i.v)) ∧
    Evaluation B (view M (read M K i.v)) (read M H i.v) ∧
    (∀ A, Evaluation B (view M (read M K i.v)) A → A = read M H i.v) ∧
    ∀ t, C.test (read M (read M H i.v) (nilW M).v) t ↔ C.test (read M G i.v) t

def BorelSeries (G : M.obj) :=
  ExactSeq M G ∧ (∃ K H, CodeBook B G K H) ∧
  ∀ i : N M, OnChart C (read M G i.v) ∧ C.Borel (C.test (read M G i.v))

theorem code_book (dc : DC M) {P : N M → M.obj → Prop}
    (d : FamilyD P) (c : ∀ i, Coded B (fun t => P i (C.addr t))) (G : M.obj)
    (g : ∀ (i : N M) t, C.test (read M G i.v) t ↔ P i (C.addr t)) :
    ∃ K H, CodeBook B G K H := by
  obtain ⟨L,H,u,s⟩ := choose_codes B dc d c
  obtain ⟨K,k,e⟩ := exact_seq (f:=fun i => (entry M L i).v)
    (entryD (V.const L) (Num.norm (V.root M))).v
  refine ⟨K,H,k,u,fun i => ?_⟩
  rw [e,view_eq]
  obtain ⟨⟨w,y⟩,v⟩ := s i
  refine ⟨(entry M L i).sub,w,v,fun _ a =>
    (evaluation_unique B _ w a).trans (evaluation_unique B _ w v).symm,fun t => ?_⟩
  have m := y (C.addr t)
  rw [B.fix] at m
  rw [value_eq B _ w v,column_test]
  exact (m.symm.trans (g i t).symm)

theorem collect_borel (dc : DC M) {P : N M → M.obj → Prop}
    (d : FamilyD P) (c : ∀ i, Coded B (fun t => P i (C.addr t))) :
    ∃ G : M.obj, BorelSeries B G ∧
      ∀ (i : N M) t, C.test (read M G i.v) t ↔ P i (C.addr t) := by
  obtain ⟨G,g,a⟩ := collect_sets B d
  have e := fun i => (a i).2
  exact ⟨G,⟨g,code_book B dc d c _ e,fun i =>
      ⟨(a i).1,to_borel B (coded_congr B (c i) (e i))⟩⟩,e⟩

theorem collect_slots (dc : DC M) (h : Thin r) :
    ∃ G D : M.obj, BorelSeries (tripleBasis M) G ∧ BorelSeries (playBasis M) D ∧
      (∀ (i : N M) t, (triple M).test (read M G i.v) t ↔ Slot r (lo i) (hi i) t) ∧
      (∀ (i : N M) p, (plays M).test (read M D i.v) p ↔ Isolated r (addr p) (lo i) (hi i)) := by
  obtain ⟨G,g,a⟩ := collect_borel (tripleBasis M) dc (graph_family r) (graph_coded dc h)
  obtain ⟨D,d,b⟩ := collect_borel (playBasis M) dc (dom_family r) (dom_coded dc h)
  exact ⟨G,D,g,d,fun i t => (a i t).trans (graph_test r i t),b⟩

end IU8111DC.LN
