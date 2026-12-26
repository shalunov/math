import IU632Sum
import IU632Lex

/-! Ordered quotient entries are coded by disjoint columns of one internal
real. Induction adjoins one representative at a time, also for mixed tuples. -/
open IU16410 IU823FO
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
open Classical
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def column (r : Real M) (i : N M) := tape (fun j => bit r (cp i j))

theorem rv_column {Γ : Type u} {A : Ctx M Γ} {r : Γ → Real M} {i : Γ → N M}
    (hr : RV A r) (hi : Num A i) : RV A (fun a => column (r a) (i a)) :=
  FnV.tape (hr.up.bit.call (hi.up.cp (Num.norm (V.last _))))

theorem bit_column (r : Real M) (i j : N M) : bit (column r i) j = bit r (cp i j) := by
  have h : Inside (fun j => bit r (cp i j)) := by
    rw [← (bitIn r).graph.fun_eq]
    apply graph_exists
    fd
  rw [column, h.bit_tape, bit_bool]

private theorem set_column (r x : Real M) (n : N M) :
    ∃ z : Real M, column z n = x ∧ ∀ i, i ≠ n → column z i = column r i := by
  let f := fun j : N M => if lo j = n then bit x (hi j) else bit r j
  have h : Inside f := by
    unfold f
    rw [← (bitIn x).graph.fun_eq, ← (bitIn r).graph.fun_eq]
    apply graph_exists
    fd
  refine ⟨tape f, Real.by_bit fun j => ?_, fun i hi => Real.by_bit fun j => ?_⟩
  · rw [bit_column, h.bit_tape]
    simp only [f, lo_cp, hi_cp, ite_true, bit_bool]
  · rw [bit_column, bit_column, h.bit_tape]
    simp only [f, lo_cp, ite_eq_right hi, bit_bool]

theorem nat_sub_omega (n : N M) : M.sub n.v M.omega := by
  apply D.ind (r:=fun n => M.sub n.v M.omega) _ _ _ n
  · unfold Sets.sub
    fo
  · exact fun i hi => (M.empty_spec i hi).elim
  intro k ih i hi
  rcases (mem_succ M k.v i).mp hi with h|rfl
  · exact ih i h
  · exact k.ok

/-- Only the left-tagged positions of this particular table need representatives. -/
theorem finite_columns (n : N M) (t : M.obj) :
    ∃ r : Real M, ∀ i, M.mem i n.v → ∀ q, M.mem q (quot M) →
      read M t i = leftTag M q → cls (column r (asN M i)) = q := by
  apply D.ind (r:=fun m => ∃ r : Real M, ∀ i, M.mem i m.v → ∀ q, M.mem q (quot M) →
    read M t i = leftTag M q → cls (column r (asN M i)) = q) _ _ _ n
  · unfold leftTag
    repeat' first | with_reducible apply v_cls | with_reducible apply rv_column | fo5
  · exact ⟨view M M.empty, fun i hi => (M.empty_spec i hi).elim⟩
  rintro m ⟨r, hr⟩
  have fresh : ∃ x : Real M, ∀ q, M.mem q (quot M) →
      read M t m.v = leftTag M q → cls x = q := by
    by_cases e : ∃ q, M.mem q (quot M) ∧ read M t m.v = leftTag M q
    · obtain ⟨q, hq, he⟩ := e
      obtain ⟨x, rfl⟩ := (mem_quot M q).mp hq
      exact ⟨x, fun _ _ h => (op_inj (M:=M) (he.symm.trans h)).2⟩
    · exact ⟨r, fun q hq h => (e ⟨q, hq, h⟩).elim⟩
  obtain ⟨x, hx⟩ := fresh
  obtain ⟨z, hz, old⟩ := set_column r x m
  refine ⟨z, fun i hi q hq h => ?_⟩
  rcases (mem_succ M m.v i).mp hi with e|rfl
  · let j : N M := ⟨i, nat_sub_omega m i e⟩
    have ne : asN M i ≠ m := (asN_v j).symm ▸ (ne_of_lt (a:=j) (b:=m) e)
    rw [old _ ne]
    exact hr i e q hq h
  · rw [asN_v, hz]
    exact hx q hq h

def pureSpec (n : N M) (r : Real M) (t : M.obj) :=
  ∀ p, M.mem p t ↔ ∃ i, M.mem i n.v ∧
    p = M.ordered i (leftTag M (cls (column r (asN M i))))

def pureTable (n : N M) (r : Real M) := pick M.empty (pureSpec n r)

theorem pure_spec (n : N M) (r : Real M) : pureSpec n r (pureTable n r) := by
  obtain ⟨t, ht⟩ := IU823FO.replace n.v ((V.root M).ord ((V.const M.empty).ord
    (v_cls (rv_column (.const r) (Num.norm (V.root M))))))
  have e : pureTable n r = t := pick_spec (p:=pureSpec n r) ht
    (fun z hz => M.ext _ _ fun p => (hz p).trans (ht p).symm)
  rw [e]
  exact ht

theorem v_pureTable {Γ : Type u} {A : Ctx M Γ} {r : Γ → Real M}
    (n : N M) (hr : RV A r) : V A (fun a => pureTable n (r a)) := by
  apply V.pick (r:=fun a => pureSpec n (r a)) (V.const _)
  unfold pureSpec
  apply D.all
  apply D.iff
  · fo
  apply D.ex
  apply D.and
  · fo
  apply V.eq
  · fo
  exact (V.last _).ord ((V.const _).ord (v_cls
    (rv_column hr.up.up.up (Num.norm (V.last _)))))

theorem pure_code {n : N M} {t : M.obj}
    (ht : InjTuple M n (tagged M (quot M) M.empty) t) :
    ∃ r : Real M, pureTable n r = t := by
  obtain ⟨r, hr⟩ := finite_columns n t
  have entry (i) (hi : M.mem i n.v) :
      leftTag M (cls (column r (asN M i))) = read M t i := by
    rcases (mem_tagged M _ _ _).mp (Slot.entry ht.1 hi).1 with ⟨q, hq, e⟩|⟨z, hz, _⟩
    · rw [hr i hi q hq e, e]
    · exact (M.empty_spec z hz).elim
  refine ⟨r, M.ext _ _ fun p => (pure_spec n r p).trans ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi, rfl⟩
    rw [entry i hi]
    exact (Slot.entry ht.1 hi).2
  · intro h
    obtain ⟨i, z, hi, _, hop⟩ := ht.1.1 p h
    refine ⟨i, hi, ?_⟩
    rw [entry i hi, read_spec ht.1 ⟨p, h, hop⟩]
    exact (op_iff M _ _ _).mp hop

def PureValue (M : Model.{u}) (n : N M) (W α : M.obj) :=
  ∃ t, InjTuple M n (tagged M (quot M) M.empty) t ∧ app M.mem W t (rightTag M α)

theorem d_pure (n : N M) (W : M.obj) : D (base M) (PureValue M n W) := by
  unfold PureValue InjTuple graph ExistsUnique rightTag
  simp only [app_iff, op_iff]
  fo

/-- L contains exactly the actual right outputs on pure quotient tuples.
Once L is nonempty, a saved member totalizes the real decoder outside L. -/
theorem pure_image {κ W : M.obj} {n : N M} (hw : Witness M n (sumSet M κ) W) :
    ∃ L, (∀ α, M.mem α L ↔ M.mem α κ ∧ PureValue M n W α) ∧
      (L = M.empty ∨ Onto (M:=M) (cantor M) (fun a => M.mem a L)) := by
  obtain ⟨L, hL⟩ := sep κ (d_pure n W)
  refine ⟨L, hL, ?_⟩
  by_cases he : L = M.empty
  · exact .inl he
  right
  obtain ⟨saved, hs, _⟩ := M.foundation L he
  let y := fun a => project M κ (read M W (pureTable n (view M a)))
  let f := fun a => if M.mem (y a) L then y a else saved
  have dy : V (base M) y :=
    v_project κ ((V.const W).rd (v_pureTable n (RV.view (V.root M))))
  have df : V (base M) f := V.ite (dy.mem (V.const L)) dy (V.const saved)
  obtain ⟨g, hg, act⟩ := graph_exists_on (cantor M) (B:=fun a => M.mem a L) df (by
    intro a _
    unfold f
    split
    · assumption
    · exact hs)
  refine ⟨g, hg, fun α hα => ?_⟩
  obtain ⟨hκ, t, ht, hap⟩ := (hL α).mp hα
  obtain ⟨r, hr⟩ := pure_code ht
  have eq : y r.v = α := by
    unfold y
    rw [view_eq, hr, read_spec hw.1 hap, project_right hκ]
  have ap := act r.v ((M.power_spec _ _).mpr r.sub)
  unfold f at ap
  rw [eq, ite_eq_left hα] at ap
  exact ⟨_, (M.power_spec _ _).mpr r.sub, ap⟩

end InvariantsUniversality.Chapter6.InternalJ
