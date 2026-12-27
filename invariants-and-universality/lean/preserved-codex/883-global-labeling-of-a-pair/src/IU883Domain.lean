import IU883RowLimit
open IU16410 IU823FO IU823FO.Machine IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
universe u
namespace IU883.Global
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {a b : Γ → Real M} {f g : Γ → M.obj}
variable {x y z w : Real M} {p n m r s t : N M} {F G : M.obj}

def cell (x : Real M) (p i j : N M) := pick (0 : N M) (Holds x p i j)
theorem cell_num (h : RV A a) (q : Num A i) (r : Num A j) (s' : Num A k) :
    Num A (fun t => cell (a t) (i t) (j t) (k t)) := by
  apply Num.pick (r:=fun t => Holds (a t) (i t) (j t) (k t))
  exact holds_d h.up q.up r.up s'.up (Num.norm (V.last _))

theorem limit_run (a : Approached x p)
    (d : ∀ i, i < lo (lo p) → ∀ j, ∃ v, Holds x p i j v) : Total x p := by
  have unique {i j u v : N M} (h : Holds x p i j u) (k : Holds x p i j v) : u = v := by
    obtain ⟨_,_,_,l,r⟩ := (Near.both h k).get a
    exact l.symm.trans r
  have b (i) (l : i < lo (lo p)) (j) : Holds x p i j (cell x p i j) := by
    obtain ⟨v,h⟩ := d i l j
    have e : cell x p i j = v := pick_spec h (fun _ u => unique u h)
    rwa [e]
  have v : FnV (base M) (fun z => cell x p (asN M z)) :=
    cell_num (RV.const _) (Num.const _) (Num.norm (V.root _)).up (Num.norm (V.last _))
  obtain ⟨F,h⟩ := seq_exists M (f:=fun i => graphOf (cell x p i)) v.graph
  have g (i : N M) : Graph (cell x p i) (read M F i.v) := by
    have u := v.internal i.v
    rw [asN_v] at u
    rw [h]; exact u.graph
  have e (i) : entry M F i = cell x p i := (g i).fun_eq
  have f : Prior x p F (lo (lo p)) := by
    intro i l j
    rw [e]; exact b _ l _
  obtain ⟨_,_,_,k⟩ := a 0
  refine ⟨F,k.1,fun i l => ⟨?_,fixed_to_row a l f⟩,fun j => ?_⟩
  · rw [e]; exact g _
  · obtain ⟨_,G,r,t⟩ := Near.get (f _ k.1 j) a
    rw [← t]; exact r.2.2 _

/-- Test k checks approachability through length k and one stabilized
cell. Gaps in the register range impose no stabilization requirement. -/
def Test (x : Real M) (p k : N M) :=
  (∃ y G, Close x y k ∧ Run y p G) ∧
  (lo k < lo (lo p) → ∃ v, Holds x p (lo k) (hi k) v)

theorem test_d (h : RV A a) (q : Num A i) (t' : Num A j) :
    D A (fun z => Test (a z) (i z) (j z)) := by
  apply D.and
  · apply D.exR; apply D.ex
    have y' := RV.view (V.last A).up
    exact (Causal.close_d h.up.up y' t'.up.up).and (run_d y' q.up.up (V.last _))
  · apply D.imp (t'.lo.lt q.lo.lo)
    apply D.exN
    exact holds_d h.up q.up t'.lo.up t'.hi.up (Num.norm (V.last _))

theorem total_test (x : Real M) (p : N M) : Total x p ↔ ∀ k, Test x p k := by
  constructor
  · rintro ⟨F,h⟩ k
    exact ⟨⟨x,F,refl_close _ _,h⟩,fun l => ⟨_,run_fixed h _ l _⟩⟩
  · intro h
    apply limit_run (fun k => (h k).1)
    intro i l j
    have e := (h (cp i j)).2
    rw [lo_cp,hi_cp] at e
    exact e l

theorem test_open (h : Test x p n) : ∃ k, ∀ y, Close x y k → Test y p n := by
  obtain ⟨⟨z,F,l,r⟩,u⟩ := h
  by_cases t : lo n < lo (lo p)
  · obtain ⟨v,k,e⟩ := u t
    refine ⟨plus n k,fun y g => ⟨⟨z,F,trans_close (switch_close (restrict_close g (leP _ _))) l,r⟩,
      fun _ => ⟨v,k,?_⟩⟩⟩
    exact fun w G j => e w G (trans_close (restrict_close g (leQ _ _)) j)
  · exact ⟨n,fun _ g => ⟨⟨z,F,trans_close (switch_close g) l,r⟩,fun s => (t s).elim⟩⟩

theorem result_local (h : Total x p) (i : N M) :
    ∃ k, ∀ y, Close x y k → Total y p → bit (result x p) i = bit (result y p) i := by
  obtain ⟨F,r⟩ := h
  obtain ⟨k,e⟩ := run_fixed r _ r.1 i
  refine ⟨k,?_⟩
  rintro y l ⟨G,g⟩
  rw [← out_run r,← out_run g]
  exact (e _ _ l g).symm

end IU883.Global
