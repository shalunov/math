import IU885Loop

/-! Actual recovery, including at nonstandard input positions.
If the requested bit did not halt correctly, internal induction would
give a live configuration after every prefix. At a uniformly deciding
prefix the very same program must give the requested answer. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF Column Machine
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {k i r n w p a b t c d q X G C L K u : M}
noncomputable section

def Here (p X i a k r n : M) :=
  ∃ w, w ∈ₘ ωₘ ∧ Path k i r n w ∧ Live p X i a w n

theorem program_at (hk : k ∈ₘ ωₘ) :
    ∃ p a, Program p ∧ Loop p a ∧
      ∀ X i, i ∈ₘ ωₘ → ∃ w, w ∈ₘ ωₘ ∧ Seed k i w ∧ Live p X i a w ∅ₘ := by
  have b : Build ∅ₘ (fun p => ∃ a, Loop p a ∧ StartOp (dbl M) (succ k) p ∅ₘ a) :=
    link (L:=fun a p => StartOp (dbl M) (succ k) p ∅ₘ a) (R:=fun a p => Loop p a)
      (fun _ ha => can_start _ (next_nat hk) _ _ zero_nat ha) (fun _ ha => loop_code ha)
      (fun _ _ _ z f => ⟨_,f,z⟩)
  obtain ⟨_,_,h,f⟩ := b _ _ (Ready.empty (num_nat 1)) (num_lt (by decide : 0 < 1))
    (fun _ t => zero _ (edge_iff.mp t))
  obtain ⟨p,g,e⟩ := totalize h.1
  obtain ⟨a,o,u⟩ := f p e
  refine ⟨p,a,g,o,fun X i hi => ?_⟩
  obtain ⟨w,v,l⟩ := address_total twice_graph (next_nat hk) hi
  obtain ⟨R,s,z⟩ := initial_regs i hi
  have live : Live p X i ∅ₘ i ∅ₘ := ⟨R,At.start s z,z.1,
    z.2 _ (num_nat 1) (Ne.symm pair01.2.2),z.2 _ (num_nat 2) p02.symm⟩
  exact ⟨w,v,⟨_,mem_succ _,l⟩,move0 live (u _ _ hi l)⟩

theorem appended (w n : Index M) (d : Bool) (e : n.val ∈ₘ r ↔ d = true) :
    Append r n.val w.val (push true (push d w)).val := by
  refine ⟨_,_,_,low_edge w,?_,low_edge (push d w),mem_succ _⟩
  cases d
  · exact .inr ⟨fun h => Bool.noConfusion (e.mp h),rfl⟩
  · exact .inl ⟨e.mpr rfl,mem_succ _⟩

def Correct (p X i t : M) :=
  (i ∈ₘ t ∧ Runs p X i (num 1)) ∨ (¬i ∈ₘ t ∧ Runs p X i ∅ₘ)

theorem cycle (read : Readout G C) (h : Table G L c)
    (j : Interleave c b u) (z : Interleave u r X)
    (l : edge L k K) (o : r ∈ₘ K) (e : edge G r t) (f : Loop p a)
    (hn : n ∈ₘ ωₘ) (v : Here p X i a k r n) (bad : ¬Correct p X i t) :
    ¬ Decided G K i r n ∧ Here p X i a k r (succ n) := by
  obtain ⟨w,hw,path,s⟩ := v
  let y : Index M := ⟨w,hw⟩
  let m : Index M := ⟨n,hn⟩
  obtain ⟨yes,no⟩ := f X i y m s
  obtain ⟨flag,bit⟩ := h.2 k i r n K hn l y path
  have test := (port_read j z false y).trans flag
  have miss : ¬ Decided G K i r n := by
    intro d
    have q := yes (test.mpr d)
    have val := (port_read j z true y).trans (bit.trans (reply_at read e o d))
    unfold ExitBit at q
    rw [val] at q
    exact bad q
  obtain ⟨d,t',s'⟩ := no (mt test.mp miss)
  exact ⟨miss,_,(push true (push d y)).property,
    advance path (appended y m d ((read_odd z m).symm.trans t')),s'⟩

set_option maxHeartbeats 7500000 in
set_option maxRecDepth 8000 in
theorem recovery (read : Readout G C) (series' : Series G L) (h : Table G L c)
    (j : Interleave c b u) (z : Interleave u r X)
    (l : edge L k K) (o : r ∈ₘ K) (e : edge G r t) : Computes X t := by
  obtain ⟨p,a,g,f,q⟩ := program_at (series'.1.val l).1
  refine ⟨p,g,fun i hi => ?_⟩
  change Correct p X i t
  by_contra bad
  have step := fun n hn v => cycle read h j z l o e f (n:=n) hn v bad
  obtain ⟨w,hw,d,v⟩ := q X i hi
  have all := omega_induction (Here p X i a k r) (by iu884_formula)
    ⟨w,hw,rooted d r,v⟩ (fun n hn v => (step n hn v).2)
  obtain ⟨n,hn,m⟩ := eventually_decided series' l i hi r
  exact (step n hn (all n hn)).1 m

end
end InvariantsUniversality.Internal884.Q885
