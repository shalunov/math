import IU225FiniteCertMerge

open IU16410 IU823FO Classical
open IU823FO.Machine IU225.PackedProgram IU225.FiniteCert
noncomputable section
namespace IU225.FiniteCert
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 4700

private theorem one : (1 : N M) = S 0 := rfl
private theorem seqv {a b : N M} : S a = S b ↔ a = b :=
  ⟨injS,congrArg S⟩
private theorem zs (a : N M) : (0 : N M) ≠ S a := Ne.symm (sn a)

private theorem entry_num {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj} {j i : Γ → N M}
    (hf : V A f) (hj : Num A j) (hi : Num A i) :
    Num A (fun a => entry M (f a) (j a) (i a)) :=
  Num.val (hf.rd hj.v) hi

private theorem rule_from_previous {o : Fn M} (ho : Inside o) {F : M.obj}
    {c k r : N M} {f : Fn M} (row : Row o F k r f)
    (previous : ∀ j, j < k → ∀ i, ∃ w, Valid o c w ∧ Known w j i (entry M F j i))
    (i : N M) :
    ∃ w t, Valid o c w ∧ Rule o r w k i (f i) t := by
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨a,rfl,rfl⟩|
    ⟨j,hj,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,min⟩⟩|
    ⟨j,l,hj,hl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|
    ⟨j,l,m,hj,hl,hm,rfl,rfl⟩ <;>
    simp only [Rule,lo_cp,hi_cp,one,seqv,zs,sn,eq_self,true_and,false_and,
      and_true,or_false,false_or]
  · exact ⟨0,0,empty_valid _ c⟩
  · exact ⟨0,0,empty_valid _ c⟩
  · exact ⟨0,0,empty_valid _ c⟩
  · obtain ⟨w,h,z⟩ := previous j hj i
    exact ⟨w,0,h,hj,known_ready z,(known_value_eq z).symm⟩
  · obtain ⟨w,h,z⟩ := previous j hj i
    exact ⟨w,0,h,hj,known_ready z,congrArg lo (known_value_eq z).symm⟩
  · obtain ⟨w,h,z⟩ := previous j hj i
    exact ⟨w,0,h,hj,known_ready z,congrArg hi (known_value_eq z).symm⟩
  · obtain ⟨w,h,hits⟩ := merge_finite ho
      (p := fun a w => Known w j (cp i a) (entry M F j (cp i a)))
      (by apply known_d <;> repeat' first | with_reducible apply entry_num | fo4)
      (fun a _ _ e p => e _ _ _ p) (S (f i))
      (fun a _ => previous j hj (cp i a))
    have selected := hits (f i) (next _)
    rw [(min i).1] at selected
    refine ⟨w,0,h,hj,selected,fun b hb => ?_⟩
    have e := hits b (ltS.mpr (Or.inr hb))
    exact ⟨known_ready e,fun z => (min i).2 b hb ((known_value_eq e).symm.trans z)⟩
  · obtain ⟨v,hv,via⟩ := previous l hl i
    obtain ⟨w,hw,answer⟩ := previous j hj (entry M F l i)
    let u := combine v w
    have viaU := combine_extends_left v w _ _ _ via
    have answerU := combine_extends_right hv hw _ _ _ answer
    refine ⟨u,0,merge_valid hv hw,hj,hl,known_ready viaU,?_⟩
    rw [known_value_eq viaU]
    exact answerU
  · obtain ⟨w,hw,left⟩ := previous j hj i
    obtain ⟨v,hv,right⟩ := previous l hl i
    have xl := combine_extends_left w v _ _ _ left
    have xr := combine_extends_right hw hv _ _ _ right
    refine ⟨combine w v,0,merge_valid hw hv,hj,hl,known_ready xl,known_ready xr,?_⟩
    rw [known_value_eq xl,known_value_eq xr]
  · let stepF : N M → N M → N M :=
      fun a b => entry M F l (cp (lo i) (cp a b))
    have stepF_def : Step stepF := by
      intro Γ A a b ha hb
      unfold stepF
      apply entry_num <;> fd
    obtain ⟨T,hT⟩ := trace_exists (entry M F j (lo i)) stepF_def (hi i)
    let t := tab (S (hi i)) (val M T)
    have len : lo t = S (hi i) := lo_tab _ _
    have read (a : N M) (ha : a < lo t) : look t a = val M T a :=
      look_tab (fnVal M T) (len ▸ ha)
    obtain ⟨v,hv,hzero⟩ := previous j hj (lo i)
    obtain ⟨w,hw,steps⟩ := merge_finite ho
      (p := fun a w => Known w l (cp (lo i) (cp a (val M T a)))
        (entry M F l (cp (lo i) (cp a (val M T a)))))
      (by apply known_d <;> repeat' first | with_reducible apply entry_num | fo4)
      (fun a _ _ e p => e _ _ _ p) (hi i)
      (fun a _ => previous l hl (cp (lo i) (cp a (val M T a))))
    have xzero := combine_extends_left v w _ _ _ hzero
    have nextSame (a : N M) (ha : a < hi i) :=
      combine_extends_right hv hw _ _ _ (steps a ha)
    refine ⟨combine v w,t,merge_valid hv hw,hj,hl,?_,?_,?_,?_⟩
    · rw [len]; exact next _
    · rw [read _ (by rw [len]; exact ltS.mpr (zle _)),hT.1]
      exact xzero
    · rw [read _ (by rw [len]; exact next _)]
      exact hT.unique
    · intro a ha
      rw [read _ (by rw [len]; exact ltS.mpr (Or.inr ha)),
        read _ (by rw [len]; exact IU823FO.ss.mpr ha),hT.2 a ha]
      exact nextSame a ha
  · obtain ⟨u,hu,u0⟩ := previous j hj i
    obtain ⟨v,hv,v0⟩ := previous l hl i
    obtain ⟨w,hw,w0⟩ := previous m hm i
    let a := combine u v
    have ha : Valid o c a := merge_valid hu hv
    have hb : Valid o c (combine a w) := merge_valid ha hw
    have ux := (combine_extends_left u v).trans (combine_extends_left a w) _ _ _ u0
    have vx := (combine_extends_right hu hv).trans (combine_extends_left a w) _ _ _ v0
    have wx := combine_extends_right ha hw _ _ _ w0
    refine ⟨combine a w,0,hb,hj,hl,hm,known_ready ux,known_ready vx,known_ready wx,?_⟩
    rw [known_value_eq ux,known_value_eq vx,known_value_eq wx]

/-- Full model-internal execution always has a genuinely finite
certificate of each selected cell, including nonstandard registers and
all minimization and primitive-recursion instructions. -/
theorem certify_execution {o : Fn M} (ho : Inside o) {P F : M.obj} {n k j : N M}
    (ex : Execution o n P F) (hj : j < n) (i : N M) :
    ∃ w, Valid o (cp n (cp k (IU863.pack M P n))) w ∧ Known w j i (entry M F j i) := by
  let c := cp n (cp k (IU863.pack M P n))
  suffices ∀ b : N M, ∀ j, j < b → j < n →
      ∀ i, ∃ w, Valid o c w ∧ Known w j i (entry M F j i) from this n j hj hj i
  intro b
  apply D.ind (r := fun b => ∀ j, j < b → j < n →
      ∀ i, ∃ w, Valid o c w ∧ Known w j i (entry M F j i)) _ _ _ b
  · repeat' first
      | with_reducible apply valid_d ho | with_reducible apply known_d
      | with_reducible apply entry_num | fo4
  · exact fun j hj => (lt0 _ hj).elim
  · intro b ih j hj hn i
    rcases ltS.mp hj with rfl|hj
    · obtain ⟨w,t,hw,r⟩ := rule_from_previous ho (c := c) (ex j hn).2
        (fun a ha x => ih a ha (IU823FO.trans ha hn) x) i
      by_cases ready : Ready w j i
      · have haveKnown := known_value ready
        have e := valid_agrees_execution ex hw haveKnown
        exact ⟨w,hw,e.symm ▸ haveKnown⟩
      · have hlen : j < lengthOf c := by simpa only [c,lengthOf,lo_cp] using hn
        have check : Rule o (instruction c j) w j i (entry M F j i) t := by
          exact (instruction_code P hn).symm ▸ r
        refine ⟨insertCell w j i (entry M F j i) t, inserted_valid hw ready hlen check,
          inserted_known _ _ _ _ _⟩
    · exact ih j hj hn i

theorem result_has_certificate {o : Fn M} (ho : Inside o) {c i y : N M}
    (r : IU863.Result o c i y) : ∃ w, Checks o c i y w := by
  obtain ⟨n,k,P,F,rfl,hk,_,r,rfl⟩ := r
  obtain ⟨w,h,answer⟩ := certify_execution (k := k) ho r hk i
  refine ⟨w,?_,?_,h⟩
  · simpa only [outputOf,lengthOf,hi_cp,lo_cp] using hk
  · simpa only [outputOf,hi_cp,lo_cp] using answer

/-- On oracles for which this exact code has a total execution, numerical
certificate acceptance recognizes precisely the literal Result output. -/
theorem result_iff_certificate_on_domain {o : Fn M} (ho : Inside o) {c i y : N M}
    (dom : ∃ z, IU863.Result o c i z) :
    IU863.Result o c i y ↔ ∃ w, Checks o c i y w := by
  constructor
  · exact result_has_certificate ho
  · rintro ⟨w,h⟩
    obtain ⟨z,ex⟩ := dom
    exact (checks_agrees_result h ex) ▸ ex

end IU225.FiniteCert
