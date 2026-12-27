import D8111Extinction

/-! Recover the branch on each isolated domain by an internal graph.
We never choose among arbitrary external infinite sequences. -/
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

variable {r : Real M} {p : Plays M} {q w u v : N M} {z : M.obj}
theorem longD {l : Γ → N M} (d : RV A x) (g : V A a) (m : Num A i)
    (s : Num A j) (n : Num A k) (t : Num A l) :
    D A (fun y => Long (x y) (a y) (i y) (j y) (k y) (l y)) :=
  (D.pre s t).and ((n.lt t.lo).and (stageAtD d g m t))

theorem compatible (e : Pre w u) (d : Pre w v) (h : ¬Split w u v) :
    Pre u v ∨ Pre v u := by
  rcases e.1 with l|l
  · have p : Pre u w := ⟨.inl l.symm,fun i b => (e.2 i (by rwa [l])).symm⟩
    exact .inl (p.trans d)
  rcases d.1 with t|t
  · have p : Pre v w := ⟨.inl t.symm,fun i b => (d.2 i (by rwa [t])).symm⟩
    exact .inr (p.trans e)
  exact or_iff_not_imp_left.mpr fun a => not_not.mp fun b => h ⟨⟨e,l⟩,⟨d,t⟩,a,b⟩

def selected (r : Real M) (z : M.obj) (q w i : N M) := minim (Long r z q w i)
def isolatedBranch (r : Real M) (z : M.obj) (q w i : N M) :=
  look (selected r z q w i) i
theorem selectedD (d : RV A x) (g : V A a) (m : Num A i) (s : Num A j) (n : Num A k) :
    Num A (fun y => selected (x y) (a y) (i y) (j y) (k y)) :=
  minD (P:=fun y => Long (x y) (a y) (i y) (j y) (k y))
    (longD d.up g.up m.up s.up n.up (Num.norm (V.last A)))

theorem isolatedBranchD (d : RV A x) (g : V A a) (m : Num A i) (s : Num A j) :
    FnV A (fun y => isolatedBranch (x y) (a y) (i y) (j y)) :=
  let n := Num.norm (V.last A)
  (selectedD d.up g.up m.up s.up n).look n

theorem selected_spec (h : Isolated r z q w) (i : N M) :
    Long r z q w i (selected r z q w i) :=
  (min_spec (P:=Long r z q w i) (fun m => longD (RV.const _) (V.const _)
    (Num.const _) (Num.const _) (Num.const _) m) (h.2 i)).1

theorem on_isolated (h : Isolated r (addr p) q w) :
    Inside (isolatedBranch r (addr p) q w) ∧ Branch r (addr p) (isolatedBranch r (addr p) q w) := by
  have b : Inside (isolatedBranch r (addr p) q w) :=
    (isolatedBranchD (A:=base M) (RV.const _) (V.const _) (Num.const _) (Num.const _)).internal M.empty
  refine ⟨b,fun n => ?_⟩
  obtain ⟨e,l,t⟩ := selected_spec h n
  apply feasible_down t.1
  refine ⟨by rw [lo_tab]; exact le_of_lt l,fun j a => ?_⟩
  rw [lo_tab] at a
  rw [look_tab b a]
  obtain ⟨d,u,v⟩ := selected_spec h j
  rcases compatible d e (fun s => h.1 ⟨_,_,s,v,t⟩) with g|g
  · exact g.2 j u
  exact (g.2 j (trans a l)).symm

theorem projection_iff (t : Thin r) (p : Plays M) :
    Projection r p ↔ Domain r (addr p) := by
  constructor
  · rintro ⟨_,u,b⟩; exact has_domain t u b
  rintro ⟨q,w,h⟩
  exact ⟨_,on_isolated h⟩

end IU8111DC
