import PlayCodeSyntax824

/-! Interpret the first coordinate of a play as the random input and
the second as the counterplay. Each circuit node denotes a definable
event on this same chart, with the original NOR equations. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace Brief824.Degree.PlayCode
universe u
variable {M : Model.{u}} (h : ZF M.toSets)
variable {Γ : Type u} {A : Ctx M Γ} {b : Γ → M.obj} {i : Γ → N M}
variable {q X : M.obj}

def first (M : Model.{u}) (z : M.obj) := tape (val M (firstObj M z))
def second (M : Model.{u}) (z : M.obj) := tape (val M (secondObj M z))
def node (M : Model.{u}) (q : M.obj) (j : N M) (z : M.obj) :=
  ∃ U, Circuit.correct M.toSets q (graphOf (bit (second M z)))
    (graphOf (bit (first M z))) U ∧ M.mem j.v U

theorem first_addr (p : Plays M) : first M (addr p) = tape p.1.val := by
  change tape (val M (firstObj M (M.ordered (graphOf p.1.val) (graphOf p.2.val)))) = _
  rw [fst_pair,p.1.2.graph.fun_eq]

theorem second_addr (p : Plays M) : second M (addr p) = tape p.2.val := by
  change tape (val M (secondObj M (M.ordered (graphOf p.1.val) (graphOf p.2.val)))) = _
  rw [snd_pair,p.2.2.graph.fun_eq]

include h
theorem nodeD (cp : code M.toSets q) (u : Num A i) (v : V A b) :
    D A (fun z => node M q (i z) (b z)) := by
  apply D.ex
  let a := (FnV.rd (sndD v)).tape.bit.graph
  let c := (FnV.rd (fstD v)).tape.bit.graph
  exact (correctD h cp a.up c.up (V.last A)
    (fun _ => bit_graph_real h _) (fun _ => bit_graph_real h _)).and
    (u.v.up.mem (V.last A))

theorem node_at (cp : code M.toSets q) (z : M.obj) :
    ∃ U, Circuit.correct M.toSets q (graphOf (bit (second M z)))
      (graphOf (bit (first M z))) U ∧
      ∀ j, node M q j z ↔ M.mem j.v U := by
  obtain ⟨U,c,e⟩ := Circuit.semantics h cp (bit_graph_real h (second M z))
    (bit_graph_real h (first M z))
  exact ⟨U,c,fun j => ⟨fun ⟨Y,r,t⟩ => e Y r ▸ t,fun t => ⟨U,c,t⟩⟩⟩

theorem leaf_first (cp : code M.toSets q) {j : N M} {k : M.obj}
    (a : idx M.toSets M.one k j.v) (z : M.obj) :
    node M q j z ↔ (bit (first M z) ⟨k,a.2.1⟩).v = M.one := by
  obtain ⟨U,c,e⟩ := node_at h cp z
  have g : M.mem M.one M.two := (h.succ_iff ..).mpr (.inl rfl)
  rw [e,c.2 _ _ _ a,← bit_graph_read h (first M z) ⟨k,a.2.1⟩]
  simp only [Ne.symm h.zero_ne_one,g,false_and,false_or,not_true_eq_false,true_and,or_false]

theorem leaf_second (cp : code M.toSets q) {j : N M} {k : M.obj}
    (a : idx M.toSets M.empty k j.v) (z : M.obj) :
    node M q j z ↔ (bit (second M z) ⟨k,a.2.1⟩).v = M.one := by
  obtain ⟨U,c,e⟩ := node_at h cp z
  have g : M.mem M.empty M.two := h.zero_le (h.succ_nat h.zero_nat)
  rw [e,c.2 _ _ _ a,← bit_graph_read h (second M z) ⟨k,a.2.1⟩]
  simp only [h.zero_ne_one,g,false_and,not_true_eq_false,true_and,or_false]

theorem nor_node (cp : code M.toSets q) {j : N M} {a k : M.obj}
    (b : idx M.toSets a k j.v) (t : ¬ M.mem a M.two) (z : M.obj) :
    node M q j z ↔ ∀ l : N M, edge M.toSets q j.v l.v → ¬ node M q l z := by
  obtain ⟨U,c,e⟩ := node_at h cp z
  have n : a ≠ M.empty := fun w => t (w.symm ▸ h.zero_le (h.succ_nat h.zero_nat))
  have m : a ≠ M.one := fun w => t (w.symm ▸ (h.succ_iff ..).mpr (.inl rfl))
  rw [e,c.2 _ _ _ b]
  simp only [n,m,t,false_and,false_or,not_false_eq_true,true_and,e]
  constructor
  · exact fun f l => f l.v
  rintro f l ⟨x,d,k'⟩
  exact f ⟨l,d.2.1⟩ ⟨x,d,k'⟩

theorem output_node (cp : code M.toSets q) {j : N M}
    (a : idx M.toSets M.two M.empty j.v) (p : Plays M) :
    node M q j (addr p) ↔
      I M.toSets q (graphOf (bit (tape p.2.val))) (graphOf (bit (tape p.1.val))) := by
  obtain ⟨U,c,e⟩ := node_at h cp (addr p)
  rw [first_addr,second_addr] at c
  rw [e]
  obtain ⟨V,w,b⟩ := Circuit.all_tests h cp (bit_graph_real h (tape p.2.val))
    (bit_graph_real h (tape p.1.val))
  obtain ⟨Y,_,g⟩ := Circuit.semantics h cp (bit_graph_real h (tape p.2.val))
    (bit_graph_real h (tape p.1.val))
  have u := (g U c).trans (g V w).symm
  rw [u,I,b]
  exact ⟨fun t => ⟨_,a,t⟩,fun ⟨_,d,t⟩ => Address.index_unique h d a ▸ t⟩

end Brief824.Degree.PlayCode
