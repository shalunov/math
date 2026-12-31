import CohenInternal.Programs
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R V Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

theorem realize (h : Test P) : ∃ p, ∀ i x, bit (run p x) i = 1 ↔ P i x := by
  obtain ⟨p,t⟩ := h
  exact ⟨p,fun i x => (run_spec _ _ _).trans (t i x).symm⟩

theorem prior (h : TLe A B) : ∃ p, ∀ R, run p (graph (join B R)) = graph A := by
  obtain ⟨p,f⟩ := below_graph h
  have q := test_bit (M:=M) ((ident.left.add ident.left).pair ident.right)
  obtain ⟨d,k⟩ := realize q
  have v (R) : run d (graph (join B R)) = graph B := by
    apply Real.by_mem
    intro i
    rw [← bit_one,← bit_one,k,graph_pair,graph_spec,(join_spec B R _).1]
  obtain ⟨m,w⟩ := (test_comp p d ident).exists_op (F:=fun x => run p (run d x))
  refine ⟨m,fun R => ?_⟩
  rw [w]
  exact (congrArg (run p) (v R)).trans f

def Splice (p q s : Op M) :=
  ∀ x A B, run p x = graph A → run q x = graph B → run s x = graph (join A B)

theorem stitch (p q : Op M) : ∃ s, Splice p q s := by
  have d := (compDiv (Null M)).ap ident.left
  have k := d.left.pair ident.right
  have c := Check.eq d.right (kon 0)
  obtain ⟨s,b⟩ := realize (((test_check c).both (test_run p k)).either
    ((test_check c.neg).both (test_run q k)))
  refine ⟨s,fun x A B e f => Real.by_mem fun i => ?_⟩
  rw [← bit_one,← bit_one,b,e,f,graph_pair,graph_pair,graph_spec]
  obtain ⟨j,t|t⟩ := parity (lo i)
  · simp only [t,div_even,lo_cp,hi_cp,true_and,not_true,false_and,
      or_false]
    exact iff_of_eq (congrArg (fun n => n = hi i) (join_spec A B j).1.symm)
  simp only [t,div_odd,lo_cp,hi_cp,nz,false_and,not_false_eq_true,
    true_and,false_or]
  exact iff_of_eq (congrArg (fun n => n = hi i) (join_spec A B j).2.symm)

def Strike (p q : Op M) (n : N M) (x : Real M) :=
  ∃ w, Mark (run (Consumer.pull p) x) n w ∧ Shows (Consumer.queries w) (run q x)

theorem strike_test (p q : Op M) : Test (Strike p q) := by
  apply Test.ex (F:=fun i w x =>
    Mark (run (Consumer.pull p) x) i w ∧ Shows (Consumer.queries w) (run q x))
  exact ((test_run (Consumer.pull p) (ident.left.pair ident.right)).congr
    fun _ _ => bit_one).both (test_dep q (Consumer.queriesPC ident.right))

theorem strike_exact (h : run p X = graph A) (k : run q X = graph R) :
    MartinLof A R ↔ ∃ n, ¬Strike p q n X := by
  rw [(Consumer.pull_spec h).2.2]
  simp only [AllOpen,OpenAt,not_forall,Strike,k,Consumer.queries_spec]

theorem avoid_three (p q : Op M) (n : N M) : Three (fun x => ¬Strike p q n x) := by
  apply (universal ((two_neg (strike_test p q)).pre (kon n))).congr
  exact fun _ => ⟨fun t => t 0,fun t _ => t⟩

end CohenWords.Internal
