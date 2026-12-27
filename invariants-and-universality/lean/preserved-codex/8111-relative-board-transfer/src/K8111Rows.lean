import K8111Family

/-! Separate each row from the single packed subset and collect
the binary graphs by Replacement. The internal sequence uses the
same entry convention as the outer BoardSequence. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M I : Model.{u}}
set_option maxHeartbeats 1700000
set_option maxRecDepth 4300

namespace Packed
variable {p : Real M} {u : Real I} {F G H : M.obj}

def rowSet (p : Real M) (i : N M) :=
  Chart.part M M.omega (fun z => Mark p i (asN M z))

theorem row_spec (p : Real M) (i : N M) (z : M.obj) :
    M.mem z (rowSet p i) ↔ M.mem z M.omega ∧ Mark p i (asN M z) :=
  Chart.part_spec (((Num.const i).cp (Num.norm (V.root M))).v.mem (V.const p.v)) z

def unpackRow (p : Real M) (i : N M) : Real M :=
  ⟨rowSet p i,fun z h => ((row_spec p i z).mp h).1⟩

theorem row_test (p : Real M) (i j : N M) :
    M.mem j.v (unpackRow p i).v ↔ Mark p i j := by
  change M.mem j.v (rowSet p i) ↔ _
  rw [row_spec,asN_v,and_iff_right j.ok]

theorem row_def {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} (p : Real M)
    (n : Num A i) : RV A (fun x => unpackRow p (i x)) := by
  apply V.pick (r:=fun x a => ∀ z, M.mem z a ↔ M.mem z M.omega ∧ Mark p (i x) (asN M z))
    (V.const _)
  apply D.all
  let z := V.last A.up
  exact (z.mem (V.last A).up).iff
    ((z.mem (V.const _)).and ((n.up.up.cp (Num.norm z)).v.mem (V.const p.v)))

theorem collect_rows (u : Real I) :
    ∃ K : I.obj, ExactSeq I K ∧ ∀ i : N I,
      Graph (bit (entry I K i)) (read I K i.v) ∧ entry I K i = unpackRow u i := by
  obtain ⟨K,g,e⟩ := exact_seq (f:=fun i => binary (unpackRow u i))
    (row_def u (Num.norm (V.root I))).bit.graph
  refine ⟨K,g,fun i => ?_⟩
  have h : Graph (bit (unpackRow u i)) (read I K i.v) := by
    rw [e]
    exact (bitIn _).graph
  have d : entry I K i = unpackRow u i := by
    rw [entry,IU821FO.row,h.fun_eq]
    exact view_eq _
  exact ⟨d.symm ▸ h,d⟩

theorem mark_image (E : Inclusion I M) (e : E.real u = p) (i j : N I) :
    Mark u i j ↔ Mark p (E.num i) (E.num j) := by
  rw [← e,Mark,Mark,← E.cp_eq]
  exact (E.mem _ _).symm

theorem recover_entry (E : Inclusion I M) (e : E.real u = p)
    (s : BoardSequence M F p G H) (i : N I) :
    E.real (unpackRow u i) = entry M G (E.num i) := by
  apply Real.by_mem
  intro k
  obtain ⟨j,rfl⟩ := E.onto k
  exact (E.mem j.v (unpackRow u i).v).trans ((row_test u i j).trans
    ((mark_image E e i j).trans (s.2.1 (E.num i) (E.num j))))

/-- K and J are one inner sequence of codes and the corresponding
inner evaluation objects. No outer evaluation object is assumed to
belong to the inner model. -/
structure Copies (E : Inclusion I M) (G : M.obj) (K J : I.obj) : Prop where
  codes : ExactSeq I K
  evaluations : ExactSeq I J
  graphs : ∀ i : N I, Graph (bit (entry I K i)) (read I K i.v)
  aligned : ∀ i, E.real (entry I K i) = entry M G (E.num i)
  well : ∀ i, Well (entry I K i)
  evaluated : ∀ i : N I, Evaluation (playBasis I) (entry I K i) (read I J i.v)

theorem copies (E : Inclusion I M) (e : E.real u = p)
    (s : BoardSequence M F p G H) : ∃ K J, Copies E G K J := by
  obtain ⟨K,g,v⟩ := collect_rows u
  have b (i) : E.real (entry I K i) = entry M G (E.num i) := by
    rw [(v i).2]
    exact recover_entry E e s i
  have w (i) : Well (entry I K i) := by
    apply E.downward
    rw [b]
    exact (s.2.2.1 (E.num i)).1.1
  obtain ⟨J,d,a⟩ := values_sequence (playBasis I) (F:=entry I K)
    (fun n => entryD (V.const K) n) w
  exact ⟨K,J,g,d,fun i => (v i).1,b,w,a⟩

end Packed

end IU8111DC
