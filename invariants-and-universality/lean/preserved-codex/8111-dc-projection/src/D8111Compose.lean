import D8111Evaluation

/-! Evaluation commutes with grafting a sequence below the root. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

variable (B : Basis C) {r : Real M} {F : N M → Real M} {l : N M}
theorem gate_union (z : M.obj) (w : N M) (P Q : N M → Prop) :
    gate B z (unionTag M) w P Q ↔ ∃ i, P (child w i) := by
  simp only [gate,unionTag,lo_cp,show (1 : N M) = S 0 from rfl,
    Ne.symm (sn (0 : N M)),ne_eq,false_and,not_true_eq_false,or_false,true_and]
theorem gate_comp (z : M.obj) (w : N M) (P Q : N M → Prop) :
    gate B z (compTag M) w P Q ↔ ¬ Q (child w 0) := by
  simp only [gate,compTag,lo_cp,show (1 : N M) = S 0 from rfl,sn,
    ne_eq,false_and,not_true_eq_false,or_false,true_and,false_or,and_false]
theorem gate_leaf (z : M.obj) (w k : N M) (P Q : N M → Prop) :
    gate B z (leafTag k) w P Q ↔ CylTest B z k := by
  have d : S (1 : N M) ≠ 1 := fun t => sn 0 (by
    have h := congrArg pred t
    change pred (S (S (0 : N M))) = pred (S 0) at h
    rwa [pred_s,pred_s] at h)
  simp only [gate,leafTag,lo_cp,hi_cp,d,sn,false_and,false_or,ne_eq,not_false_eq_true,true_and]

theorem Graft.translate (g : Graft r l F) (d : ListIn F) (h : ∀ i, Well (F i))
    (z : M.obj) (w : N M) (p : lo w ≠ 0) :
    low B r z w ↔ low B (F (first w)) z (dropW w) := by
  have v := g.well h
  apply v.induct (P:=fun s => lo s ≠ 0 → (low B r z s ↔ low B (F (first s)) z (dropW s)))
    _ _ w p
  · let n := Num.norm (V.root M)
    exact (n.lo.eq (Num.const 0)).neg.imp ((lowD B (RV.const r) (V.const z) n).iff
      (lowD B (d (firstD n)) (V.const z) (dropD n)))
  intro t ih a
  rw [recurse B r z v t,recurse B _ z (h _) (dropW t),g.2 t a]
  have e (i) (u : active (tag (F (first t)) (dropW t)) i) :
      low B r z (child t i) ↔ low B (F (first t)) z (child (dropW t) i) := by
    have s := ih i (by rwa [g.2 t a]) (by rw [len_child]; exact sn _)
    rwa [first_child t i a,drop_child t i a] at s
  unfold gate
  refine or_congr (and_congr_right fun m => exists_congr fun i => e i (.inl m))
    (or_congr (and_congr_right fun m => not_congr (e 0 (.inr ⟨m,rfl⟩))) Iff.rfl)

def eval (r : Real M) (z : M.obj) := low B r z (nilW M)
theorem evalD (h : RV A x) (u : V A a) : D A (fun v => eval B (x v) (a v)) :=
  lowD B h u (Num.const _)
theorem Graft.branch (g : Graft r l F) (d : ListIn F) (h : ∀ i, Well (F i))
    (z : M.obj) (i : N M) :
    low B r z (child (nilW M) i) ↔ eval B (F i) z := by
  have p := g.translate B d h z (child (nilW M) i) (by rw [len_child]; exact sn _)
  rwa [first_child_zero _ _ len_nil,drop_child_zero _ _ len_nil] at p

theorem union_code (d : ListIn F) (h : ∀ i, Well (F i)) :
    ∃ r : Real M, Well r ∧ ∀ z, eval B r z ↔ ∃ i, eval B (F i) z := by
  obtain ⟨q,g⟩ := graft_exists (unionTag M) d
  refine ⟨q,g.well h,fun z => ?_⟩
  rw [eval,recurse B q z (g.well h),g.1 _ len_nil,gate_union]
  exact exists_congr (g.branch B d h z)

theorem comp_code (h : Well r) :
    ∃ q : Real M, Well q ∧ ∀ z, eval B q z ↔ ¬ eval B r z := by
  have d : ListIn (fun _ => r) := fun _ => RV.const r
  obtain ⟨q,g⟩ := graft_exists (F:=fun _ => r) (compTag M) d
  have u := g.well (fun _ => h)
  refine ⟨q,u,fun z => ?_⟩
  rw [eval,recurse B q z u,g.1 _ len_nil,gate_comp]
  exact not_congr (g.branch B d (fun _ => h) z 0)

theorem cylinder_code (k : N M) :
    ∃ r : Real M, Well r ∧ ∀ z, eval B r z ↔ CylTest B z k := by
  obtain ⟨q,u,t⟩ := leaf_exists k
  refine ⟨q,u,fun z => ?_⟩
  rw [eval,recurse B q z u,t,gate_leaf]

end IU8111DC
