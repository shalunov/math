import IU884Internal

/-! The unary receiver of §8.8.5, in the language of the exact §8.8.4
provider. A column really has coordinates (0,n), and is reindexed by
the internal bijection (0,n) ↦ n. The output is evaluated on the
degree of the literal interleaving, with no chosen representatives. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {F D Q a b d x y z q r : M}

def Degrees (D : M) := ∀ d, d ∈ₘ D ↔ Degree d
def Classes (Q : M) := ∀ q, q ∈ₘ Q ↔ Target q

theorem degree_small (h : Degree d) : d ∈ₘ power (power ωₘ) := by
  obtain ⟨t,_,e⟩ := h
  exact power_spec.mpr fun z hz => power_spec.mpr ((e z).mp hz).1

theorem class_small (h : Target q) : q ∈ₘ power (power ωₘ) := by
  obtain ⟨t,_,e⟩ := h
  exact power_spec.mpr fun z hz => power_spec.mpr ((e z).mp hz).1

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
theorem carriers (M : Type u) [lang.Structure M] [ZF M] :
    ∃ D Q : M, Degrees D ∧ Classes Q := by
  obtain ⟨D,hD⟩ := separation (power (power (ωₘ : M))) Degree (by iu884_formula)
  obtain ⟨Q,hQ⟩ := separation (power (power (ωₘ : M))) Target (by iu884_formula)
  exact ⟨D,Q,fun d => (hD d).trans (and_iff_right_of_imp degree_small),
    fun q => (hQ q).trans (and_iff_right_of_imp class_small)⟩

theorem one_iff (i : M) : i ∈ₘ num 1 ↔ i = ∅ₘ :=
  (mem_succ ∅ₘ i).trans (or_iff_right (zero i))

theorem singleton_list (t : Tape b) :
    ∃ a, TapeList (num 1) a ∧ edge a ∅ₘ b := by
  obtain ⟨a,h,e⟩ := graph_of (a:=(num 1 : M)) (b:=power ωₘ)
    (fun _ v => v = b) (by iu884_formula)
    (fun _ _ => ⟨b,power_spec.mpr t,rfl⟩) (fun _ _ _ _ k l => k.trans l.symm)
  refine ⟨a,⟨?_,h.2⟩,(e _ _).mpr ⟨(one_iff _).mpr rfl,rfl⟩⟩
  intro p hp
  obtain ⟨i,v,hi,hv,hp⟩ := h.1 _ hp
  exact ⟨i,v,hi,power_spec.mp hv,hp⟩

theorem unary_domain (s : Degrees D) :
    ∃ B : M, ∀ g, g ∈ₘ B ↔ DegreeTuple (num 1) g := by
  obtain ⟨B,e⟩ := separation (power (prod (num 1) D))
    (fun g => MapOn g (num 1) D) (by iu884_formula)
  refine ⟨B,fun g => (e g).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,h⟩
    refine ⟨?_,h.2⟩
    intro p hp
    obtain ⟨i,d,hi,hd,k⟩ := h.1 _ hp
    exact ⟨i,d,hi,(s d).mp hd,k⟩
  · intro h
    have k : MapOn g (num 1) D := by
      refine ⟨?_,h.2⟩
      intro p hp
      obtain ⟨i,d,hi,hd,v⟩ := h.1 _ hp
      exact ⟨i,d,hi,(s d).mpr hd,v⟩
    refine ⟨power_spec.mpr ?_,k⟩
    intro p hp
    obtain ⟨i,d,hi,hd,v⟩ := k.1 _ hp
    rw [op_spec.mp v]
    exact op_mem.mpr ⟨hi,hd⟩

theorem unary_graph (s : Degrees D) (c : Classes Q) (g : MapOn F D Q) :
    ∃ G, ArbitraryMap (num 1) G ∧
      ∀ t q, edge G t q ↔ DegreeTuple (num 1) t ∧ ∃ d, edge t ∅ₘ d ∧ edge F d q := by
  obtain ⟨B,l⟩ := unary_domain s
  let R := fun t q => ∃ d, edge t ∅ₘ d ∧ edge F d q
  have ht (t : M) (u : t ∈ₘ B) : ∃ q, q ∈ₘ Q ∧ R t q := by
    have T := (l t).mp u
    obtain ⟨d,k⟩ := T.2.1 _ ((one_iff _).mpr rfl)
    obtain ⟨q,w⟩ := g.2.1 d ((s _).mpr (Graph.typed T k).2)
    exact ⟨q,(g.val w).2,d,k,w⟩
  have hu (t : M) (u : t ∈ₘ B) (q r : M) (v : R t q) (w : R t r) : q = r := by
    obtain ⟨d,k,h⟩ := v
    obtain ⟨d',k',h'⟩ := w
    obtain rfl := ((l _).mp u).2.2 _ _ _ k k'
    exact g.2.2 _ _ _ h h'
  obtain ⟨G,h,e⟩ := graph_of R (by iu884_formula) ht hu
  refine ⟨G,⟨?_,fun t a => h.2.1 _ ((l _).mpr a),h.2.2⟩,
    fun t q => (e _ _).trans (and_congr_left fun _ => l t)⟩
  intro p hp
  obtain ⟨t,q,u,v,k⟩ := h.1 _ hp
  exact ⟨t,q,(l _).mp u,(c _).mp v,k⟩

theorem flatten_one (M : Type u) [lang.Structure M] [ZF M] :
    ∃ f : M, Bijection f (prod (num 1) ωₘ) ωₘ ∧
      ∀ n, n ∈ₘ ωₘ → edge f (op ∅ₘ n) n := by
  let R := fun p n : M => IsOP ∅ₘ n p
  have h (p : M) (k : p ∈ₘ prod (num 1) ωₘ) : ∃ n, n ∈ₘ ωₘ ∧ R p n := by
    obtain ⟨i,n,l,m,rfl⟩ := prod_elim k
    obtain rfl := (one_iff _).mp l
    exact ⟨n,m,op_spec.mpr rfl⟩
  obtain ⟨f,g,e⟩ := graph_of R (by iu884_formula) h
    (fun _ _ _ _ a b => (op_inj ((op_spec.mp a).symm.trans (op_spec.mp b))).2)
  have v (n : M) (k : n ∈ₘ ωₘ) : edge f (op ∅ₘ n) n :=
    (e _ _).mpr ⟨op_mem.mpr ⟨(one_iff _).mpr rfl,k⟩,op_spec.mpr rfl⟩
  exact ⟨f,⟨g,fun _ _ _ a b =>
    (op_spec.mp ((e _ _).mp a).2).trans (op_spec.mp ((e _ _).mp b).2).symm,
    fun n k => ⟨_,v n k⟩⟩,v⟩

theorem row_of_pull {f : M} (hf : Bijection f (prod (num 1) ωₘ) ωₘ)
    (read : ∀ n, n ∈ₘ ωₘ → edge f (op ∅ₘ n) n) (t : Tape z) (p : Pull f z x) :
    Row x ∅ₘ z :=
  ⟨t,fun n hn => (hf.inj.read_pull p (read n hn)).symm.trans edge_iff.symm⟩

def AtJoin (F b z q : M) := ∃ x d, Interleave b z x ∧ DegreeOf x d ∧ edge F d q

theorem atJoin_unique (g : MapOn F D Q) (u : AtJoin F b z q) (v : AtJoin F b z r) :
    q = r := by
  obtain ⟨x,d,h,k,l⟩ := u
  obtain ⟨y,e,h',k',l'⟩ := v
  obtain rfl := interleave_unique h h'
  have eq : d = e := ZF.ext fun w => (k w).trans (k' w).symm
  subst e
  exact g.2.2 _ _ _ l l'

theorem atJoin_total (s : Degrees D) (g : MapOn F D Q) (b z : M) :
    ∃ q, q ∈ₘ Q ∧ AtJoin F b z q := by
  obtain ⟨x,h⟩ := interleave_exists b z
  obtain ⟨d,k⟩ := degree_exists x
  obtain ⟨q,l⟩ := g.2.1 d ((s d).mpr ⟨x,h.1,k⟩)
  exact ⟨q,(g.val l).2,x,d,h,k,l⟩

end InvariantsUniversality.Internal884.Q885
