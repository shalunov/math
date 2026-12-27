import TernaryUniversal1636

/-! Signed support charts. The geometric keys are the public least
separating rectangles. A nonzero residue is recorded at each key. -/
noncomputable section
namespace IU.Model1636.Hosts.Ternary.Chart
open Steps IU1632 IU1633 RealCount IU1645 TG
open Binary.Chart (Sheet Page data row Trace trace_cases domain first_eq all_keys)
open scoped Classical
abbrev NZ := {k : K // k ≠ 0}
abbrev Coef (s : Sheet) := s → NZ
abbrev Sheet3 := Σ s : Sheet, Coef s
theorem countable : Countable Sheet3 := by infer_instance
variable {A I M : Type} [CompleteBooleanAlgebra A] {p q : A}
  {r : V → RealName A} (hr : Bijection r)

def vec [Fintype I] (c : I → NZ) (a : I → J) : X := ∑ i, Finsupp.single (a i) (c i).val
theorem vec_at [Fintype I] (c : I → NZ) (a : I → J) (j : J) :
    vec c a j = ∑ i, if a i = j then (c i).val else 0 := by
  simp only [vec,Finsupp.finsetSum_apply,Finsupp.single_apply]

theorem vec_mem [Fintype I] {c : I → NZ} {a : I → J} {j : J} (hj : j ∈ (vec c a).support) :
    ∃ i, a i = j := by
  by_contra! h
  exact (Finsupp.mem_support_iff.mp hj) (by simp [vec_at,h])

theorem coeff [Fintype I] (c : I → NZ) {a : I → J} (ha : Function.Injective a) (i : I) :
    vec c a (a i) = (c i).val := by
  rw [vec_at,Finset.sum_eq_single i]
  · simp
  · exact fun j _ ne => ite_eq_right (ha.ne ne)
  · simp

theorem vec_in [Fintype I] (c : I → NZ) {a : I → J} (ha : Function.Injective a) (i : I) :
    a i ∈ (vec c a).support := Finsupp.mem_support_iff.mpr ((coeff c ha i).trans_ne (c i).property)

def co (u : X) (i : u.support) : NZ := ⟨u i.val,Finsupp.mem_support_iff.mp i.property⟩
theorem vec_support (u : X) : vec (co u) (fun i : u.support => i.val) = u := by
  unfold vec
  refine (Finset.sum_subtype u.support (fun _ => Iff.rfl) (fun j => Finsupp.single j (u j))).symm.trans ?_
  exact Finsupp.sum_single u

def Represents {s : Sheet} (r : V → RealName A) (p : A) (c : Coef s) (x : Page A s) (z : Point A) :=
  p ≤ domain x ∧ ∀ b ≤ p, ∀ a, Trace r b x a → At code b z (vec c a)

variable {s : Sheet} {c : Coef s} {x : Page A s} {z : Point A}

theorem Represents.down (h : Represents r p c x z) (hq : q ≤ p) : Represents r q c x z :=
  ⟨hq.trans h.1,fun _ hb => h.2 _ (hb.trans hq)⟩

include hr in
theorem realize (c : Coef s) (hd : p ≤ domain x) : ∃ z : Point A, Represents r p c x z := by
  let f (a : s → J) := ⨅ i, ⨅ d, coincide (x i d) (row r (a i) d)
  let _ : Nonempty V := Cardinal.mk_ne_zero_iff.mp
    ((Cardinal.mk_ord_toType lam).trans_ne (ne_of_gt (Cardinal.aleph0_pos.trans uncountable_lam)))
  have he : p ≤ ⨆ a, f a := trace_cases hr x fun _ _ a ha =>
    le_iSup_of_le a (le_iInf fun i => le_iInf fun d => below.mpr (ha i d))
  obtain ⟨k,hk⟩ := Index.select f he
  refine ⟨k.mix fun a => point code (vec c a),hd,fun b hb a ha => ?_⟩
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
    ∃ b : A, ⊥ < b ∧ b ≤ p ∧ ∃ s : Sheet, ∃ d : Coef s, ∃ x : Page A s, Represents r b d x z := by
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
  let d : Coef s := fun j => co u (e.symm j)
  have hv : vec d a = u := by
    refine Eq.trans ?_ (vec_support u)
    exact Fintype.sum_equiv e.symm _ _ (fun j => rfl)
  refine ⟨_,hc,cb.trans bp,s,d,data r a,le_iInf ?_,?_⟩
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

end IU.Model1636.Hosts.Ternary.Chart
