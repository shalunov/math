import IU632Pattern

/-! One real records the quotient columns, the hole positions, and the
order of the remaining entries. The ordinal values themselves are in y. -/
namespace InvariantsUniversality.Chapter6.InternalJ
open IU823FO Classical
noncomputable section
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

def MixedCode (n : N M) (κ y : M.obj) (r : Real M) (u : M.obj) :=
  ∃ t, Pattern n κ t ∧ Tags n κ t y ∧ Respects n κ (quot M) t u ∧
    (∀ i, M.mem i n.v → (read M t i = κ ↔ M.mem i (evenR (oddR r)).v)) ∧
    (∀ i j, M.mem i n.v → M.mem j n.v →
      (M.mem (read M t i) (read M t j) ↔
        M.mem (cp (asN M i) (asN M j)).v (oddR (oddR r)).v)) ∧
    ∀ i, Hole n κ t i → read M u i = leftTag M (cls (column (evenR r) (asN M i)))

theorem d_mixed {Γ : Type u} {A : Ctx M Γ} {y u : Γ → M.obj} {r : Γ → Real M}
    (n : N M) (κ : M.obj) (hy : V A y) (hr : RV A r) (hu : V A u) :
    D A (fun z => MixedCode n κ (y z) (r z) (u z)) := by
  unfold MixedCode Pattern Slot Tags Respects Fills InjTuple graph ExistsUnique Hole leftTag
  simp only [op_iff,app_iff]
  repeat' first | with_reducible apply v_rowValue | with_reducible apply v_cls
                | with_reducible apply rv_column | with_reducible apply rv_even
                | with_reducible apply rv_odd | fo5
  all_goals first | exact hr.up.up | exact hr.up.up.up

theorem mixed_encode {n : N M} {κ t y u : M.obj} (p : Pattern n κ t)
    (k : Tags n κ t y) (h : Respects n κ (quot M) t u) : ∃ r, MixedCode n κ y r u := by
  obtain ⟨r,hr⟩ := finite_columns n u
  obtain ⟨B,hB⟩ := sep (M:=M) n.v (p:=fun i => read M t i = κ) (by fo)
  let b : Real M := ⟨B,fun i hi => nat_sub_omega n i ((hB i).mp hi).1⟩
  obtain ⟨C,hC⟩ := sep (M:=M) M.omega (p:=fun a =>
    M.mem (read M t (lo (asN M a)).v) (read M t (hi (asN M a)).v)) (by fd)
  let c : Real M := ⟨C,fun i hi => ((hC i).mp hi).1⟩
  refine ⟨IU823FO.join r (IU823FO.join b c),t,p,k,h,?_,?_,?_⟩
  · intro i hi
    rw [odd_join,even_join]
    exact ⟨fun e => (hB _).mpr ⟨hi,e⟩,fun u => ((hB _).mp u).2⟩
  · intro i j hi hj
    let a : N M := ⟨i,nat_sub_omega n i hi⟩
    let d : N M := ⟨j,nat_sub_omega n j hj⟩
    rw [odd_join,odd_join]
    change M.mem (read M t a.v) (read M t d.v) ↔ M.mem (cp (asN M a.v) (asN M d.v)).v C
    rw [asN_v,asN_v,hC,asN_v,lo_cp,hi_cp,and_iff_right (cp a d).ok]
  · intro i hi
    obtain ⟨q,hq,e⟩ := h.free hi
    rw [even_join,hr i hi.1 q hq e,e]

/-- A strict decrease at a slot would induce another decrease below it.
Induct on the first table's ordinal values by internal foundation. -/
private theorem no_decrease {n : N M} {κ s t y : M.obj} (p : Pattern n κ t)
    (kt : Tags n κ t y) (ks : Tags n κ s y)
    (mask : ∀ i, M.mem i n.v → read M s i = κ → read M t i = κ)
    (ord : ∀ i j, M.mem i n.v → M.mem j n.v →
      M.mem (read M t i) (read M t j) → M.mem (read M s i) (read M s j))
    (i) (hi : M.mem i n.v) : ¬ M.mem (read M s i) (read M t i) := by
  apply mem_induction (A:=M.succ κ)
    (p:=fun a => ∀ j, M.mem j n.v → read M t j = a → ¬ M.mem (read M s j) a)
    (by fo) _ _ (p.1.entry hi).1 i hi rfl
  rintro _ _ ih j hj rfl down
  have ne : read M s j ≠ κ := by
    intro e
    rw [mask _ hj e,e] at down
    exact mem_irrefl M κ down
  have hy := (ks _).mpr ⟨ne,j,hj,rfl⟩
  obtain ⟨_,l,hl,el⟩ := (kt _).mp hy
  have lt : M.mem (read M t l) (read M t j) := el.symm ▸ down
  exact ih _ (p.1.entry hl).1 lt l hl rfl (el.symm ▸ ord l j hl hj lt)

theorem mixed_unique {n : N M} {κ y u v : M.obj} {r : Real M} (hk : M.Ordinal κ)
    (h : MixedCode n κ y r u) (g : MixedCode n κ y r v) : u = v := by
  obtain ⟨t,pt,kt,ht,mt,ot,ct⟩ := h
  obtain ⟨s,ps,ks,hs,ms,os,cs⟩ := g
  have mask i hi := (mt i hi).trans (ms i hi).symm
  have ord i j hi hj := (ot i j hi hj).trans (os i j hi hj).symm
  apply tuple_eq ht.1 hs.1
  intro i hi
  by_cases e : read M t i = κ
  · exact (ct i ⟨hi,e⟩).trans (cs i ⟨hi,(mask i hi).mp e⟩).symm
  have ne : read M s i ≠ κ := fun z => e ((mask i hi).mpr z)
  have l := no_decrease pt kt ks (fun j hj => (mask j hj).mpr)
    (fun j k hj hk => (ord j k hj hk).mp) i hi
  have r := no_decrease ps ks kt (fun j hj => (mask j hj).mp)
    (fun j k hj hk => (ord j k hj hk).mpr) i hi
  have eq := (hk.2.2 _ _ (pt.ord hi e) (ps.ord hi ne)).resolve_right (fun z => z.elim r l)
  rw [ht.fixed hi e,hs.fixed hi ne,eq]

end
end InvariantsUniversality.Chapter6.InternalJ
