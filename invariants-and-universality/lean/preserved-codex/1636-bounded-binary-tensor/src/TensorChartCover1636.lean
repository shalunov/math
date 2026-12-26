import TensorCharts1636

/-! Every finite support has a chart locally. Conversely, every point
in a chart represents a mixed name. -/
noncomputable section
namespace IU.Model1636.Hosts.Binary.Chart
open Steps IU1632 IU1633 RealCount IU1645 TG
open scoped Classical
variable {A I M : Type} [CompleteBooleanAlgebra A] {p q : A}
  {r : V → RealName A} (hr : Bijection r)

include hr in
theorem expose {s : Finset J} (i : s) (hn : ⊥ < p) :
    ∃ n, ⊥ < p ⊓ alone (data r (fun j : s => j.val)) i n := by
  obtain ⟨b,hb,bp,u,hu,hu'⟩ := isolate hr
    (Finset.notMem_erase i.val.1 (s.image Prod.fst)) hn
  obtain ⟨c,hc,cb,v,hv,hv'⟩ := isolate hr
    (Finset.notMem_erase i.val.2 (s.image Prod.snd)) hb
  obtain ⟨n,he⟩ := (show Function.Surjective rect from (exists_surjective_nat Rect).choose_spec) (u,v)
  refine ⟨n,hc.trans_le (le_inf (cb.trans bp) (le_inf ?_ (le_iInf ?_)))⟩
  · unfold inside; rw [he]
    exact le_inf (cb.trans hu) hv
  · rintro ⟨j,hj⟩
    unfold inside; rw [he]
    by_cases h : j.val.1 = i.val.1
    · have hh : j.val.2 ≠ i.val.2 := fun e => hj (Subtype.ext (Prod.ext h e))
      exact (hv' _ (Finset.mem_erase.mpr ⟨hh, Finset.mem_image_of_mem _ j.property⟩)).trans
        (compl_le_compl inf_le_right)
    exact (cb.trans (hu' _ (Finset.mem_erase.mpr ⟨h,Finset.mem_image_of_mem _ j.property⟩))).trans
      (compl_le_compl inf_le_left)

include hr in
theorem key {s : Finset J} (i : s) (hn : ⊥ < p) :
    ∃ b : A, ⊥ < b ∧ b ≤ p ∧ ∃ n, b ≤ first (data r (fun j : s => j.val)) i n := by
  have h := expose hr i hn
  refine ⟨_,Nat.find_spec h,inf_le_left,_,le_inf inf_le_right (le_iInf fun k => ?_)⟩
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  refine (inf_le_inf_right _ inf_le_left).trans ?_
  by_contra hh
  apply Nat.find_min h k.isLt
  exact lt_of_le_not_ge bot_le hh

include hr in
theorem all_keys (s : Finset J) (hn : ⊥ < p) :
    ∃ b : A, ⊥ < b ∧ b ≤ p ∧ ∃ k : s → ℕ, Function.Injective k ∧
      ∀ i, b ≤ first (data r (fun j : s => j.val)) i (k i) := by
  suffices ∀ t : Finset s, ∃ b : A, ⊥ < b ∧ b ≤ p ∧
      ∀ i ∈ t, ∃ n, b ≤ first (data r (fun j : s => j.val)) i n by
    obtain ⟨b,hb,bp,hi⟩ := this Finset.univ
    choose k hk using fun i => hi i (Finset.mem_univ _)
    refine ⟨b,hb,bp,k,?_,hk⟩
    intro i j e
    have hj := hk j
    rw [← e] at hj
    exact different hb ((hk i).trans inf_le_left) (hj.trans (inf_le_left.trans inf_le_left))
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨_,hn,le_rfl,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨b,hb,bp,hk⟩ := ih
    obtain ⟨c,hc,cb,n,hi⟩ := key hr i hb
    refine ⟨_,hc,cb.trans bp,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨n,hi⟩
    obtain ⟨k,h⟩ := hk j hj
    exact ⟨k,cb.trans h⟩

def vec [Fintype I] (a : I → J) : X := ∑ i, basis (a i)
theorem vec_at [Fintype I] (a : I → J) (j : J) :
    vec a j = ∑ i, if a i = j then (1 : K) else 0 := by
  simp only [vec,Finsupp.finsetSum_apply,basis,Finsupp.single_apply]

theorem vec_mem [Fintype I] {a : I → J} {j : J} (hj : j ∈ (vec a).support) :
    ∃ i, a i = j := by
  by_contra! h
  exact (Finsupp.mem_support_iff.mp hj) (by simp [vec_at,h])

theorem vec_in [Fintype I] {a : I → J} (ha : Function.Injective a) (i : I) :
    a i ∈ (vec a).support := by
  apply Finsupp.mem_support_iff.mpr
  rw [vec_at,Finset.sum_eq_single i]
  · simp
  · exact fun j _ ne => ite_eq_right (ha.ne ne)
  · simp

theorem vec_support (u : X) : vec (fun i : u.support => i.val) = u := by
  unfold vec
  refine (Finset.sum_subtype u.support (fun _ => Iff.rfl) basis).symm.trans ?_
  refine Eq.trans ?_ (Finsupp.sum_single u)
  apply Finset.sum_congr rfl
  intro i hi
  rw [(casesK (u i)).resolve_left (Finsupp.mem_support_iff.mp hi)]

def Represents {s : Sheet} (r : V → RealName A) (p : A) (x : Page A s) (z : Point A) :=
  p ≤ domain x ∧ ∀ b ≤ p, ∀ a, Trace r b x a → At code b z (vec a)

variable {s : Sheet} {x : Page A s} {z : Point A}

theorem Represents.down (h : Represents r p x z) (hq : q ≤ p) : Represents r q x z :=
  ⟨hq.trans h.1,fun _ hb => h.2 _ (hb.trans hq)⟩

include hr in
theorem realize (hd : p ≤ domain x) : ∃ z : Point A, Represents r p x z := by
  let f (a : s → J) := ⨅ i, ⨅ d, coincide (x i d) (row r (a i) d)
  let _ : Nonempty V := Cardinal.mk_ne_zero_iff.mp
    ((Cardinal.mk_ord_toType lam).trans_ne (ne_of_gt (Cardinal.aleph0_pos.trans uncountable_lam)))
  have he : p ≤ ⨆ a, f a := trace_cases hr x fun _ _ a ha =>
    le_iSup_of_le a (le_iInf fun i => le_iInf fun d => below.mpr (ha i d))
  obtain ⟨k,hk⟩ := Index.select f he
  refine ⟨k.mix fun a => point code (vec a),hd,fun b hb a ha => ?_⟩
  refine Semi.Nodes.dense fun c hn cb => ?_
  obtain ⟨d,hd',dc,g,hg⟩ := pick hn (le_top.trans_eq k.total.symm)
  have h := (le_inf (dc.trans (cb.trans hb)) hg).trans (hk g)
  have ht : Trace r d x g := fun i l =>
    below.mp (le_iInf_iff.mp (le_iInf_iff.mp h i) l)
  have eq := Trace.unique hr ht (ha.down (dc.trans cb)) hd'
  subst g
  exact ⟨_,hd',dc,hg.trans (k.mix_at _ _)⟩

include hr in
theorem cover (z : Point A) (hn : ⊥ < p) :
    ∃ b : A, ⊥ < b ∧ b ≤ p ∧ ∃ s : Sheet, ∃ x : Page A s, Represents r b x z := by
  obtain ⟨b,hb,bp,i,hi⟩ := Semi.Nodes.decide_point z hn
  let u := code.symm i
  have hz : At code b z u := by unfold At; rw [piece_point,show code u = i from code.apply_symm_apply i]; exact hi
  obtain ⟨c,hc,cb,k,hk,hd⟩ := all_keys hr u.support hb
  let s := Finset.univ.image k
  let K' (j : u.support) : s := ⟨k j,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let e : u.support ≃ s := Equiv.ofBijective K' ⟨fun _ _ eq => hk (congrArg Subtype.val eq),by
    rintro ⟨n,hn'⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hn'
    exact ⟨j,rfl⟩⟩
  let a (j : s) := (e.symm j).val
  have eq (j : u.support) : a (e j) = j.val := congrArg Subtype.val (e.symm_apply_apply j)
  have hv : vec a = u := (Fintype.sum_equiv e (fun j => basis j.val) (fun j => basis (a j))
    (fun j => congrArg basis (eq j).symm)).symm.trans (vec_support u)
  refine ⟨_,hc,cb.trans bp,s,data r a,le_iInf ?_,?_⟩
  · intro j
    obtain ⟨m,rfl⟩ := e.surjective j
    apply (first_eq (x := data r (fun j : u.support => j.val)) (y := data r a) e
      (fun i d n => by unfold data; rw [eq]) m (k m) c le_rfl).mp
    exact hd m
  · intro d dc f hf
    by_cases dn : ⊥ < d
    · have ht : Trace r d (data r a) a := fun _ _ _ => rfl
      rw [Trace.unique hr hf ht dn,hv]
      exact hz.mono (dc.trans cb)
    exact (show d ≤ ⊥ from by by_contra e; exact dn (lt_of_le_not_ge bot_le e)).trans bot_le

end IU.Model1636.Hosts.Binary.Chart
