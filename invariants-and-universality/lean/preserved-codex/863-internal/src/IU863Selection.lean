import IU863Pairs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 3300

open IU823FO Classical
namespace IU863
universe u
variable {M : Model.{u}}
noncomputable section

open IU16410

def Success (f h : Real M → M.obj) (b c r : Real M) :=
  h r ≠ M.empty ∧ FiniteSet (M:=M) (h r) ∧
  ∀ z, M.mem z (h r) → ∃ x, z = degree x ∧ Fiber f b r (join c r) x

variable {f h : Real M → M.obj} {b c : Real M}
theorem success_congr (hh : DMap h) {r s : Real M} (e : degree r = degree s)
    (u : Success f h b c r) : Success f h b c s := by
  unfold Success
  rw [← hh.2 r s e]
  refine ⟨u.1,u.2.1,fun z hz => ?_⟩
  obtain ⟨x,v,a,d,t⟩ := u.2.2 z hz
  exact ⟨x,v,a,d.trans e,(join_congr e x).symm.trans (t.trans (join_congr e c))⟩

theorem success_def {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}
    (hf : DMap f) (hh : DMap h) (b c : Real M) (u : RV A x) :
    D A (fun a => Success f h b c (x a)) := by
  unfold Success Fiber
  apply D.and
  · exact D.notEq ((Field.graph hh.1 u).eq (V.const _))
  apply D.and (finite_def (Field.graph hh.1 u))
  apply D.all
  apply D.imp ((V.last _).mem (Field.graph hh.1 u.up))
  apply D.exR
  have v := RV.view (V.last A.up)
  exact ((V.last A).up.eq (V.degree v)).and
    ((D.TLe (RV.const _) v).and (((Field.graph hf.1 v).eq (V.degree u.up.up)).and
      ((V.degree (RV.join v u.up.up)).eq
        (V.degree (RV.join (RV.const _) u.up.up)))))

def trim (f h : Real M → M.obj) (b c r : Real M) :=
  if Success f h b c r then h r else M.empty

theorem trim_dmap (hf : DMap f) (hh : DMap h) (b c : Real M) :
    DMap (trim f h b c) := by
  constructor
  · apply graph_field
    have v := RV.view (V.root M)
    exact V.ite (success_def hf hh b c v) (Field.graph hh.1 v) (V.const _)
  · intro r s e
    have t : Success f h b c r ↔ Success f h b c s :=
      ⟨success_congr hh e,success_congr hh e.symm⟩
    unfold trim; rw [t, hh.2 r s e]

theorem trim_ae (u : AE (Success f h b c)) :
    AE (fun r => trim f h b c r = h r ∧ Success f h b c r) :=
  u.mono (fun _ t => ⟨ite_eq_left t,t⟩)

theorem trim_finite (f h : Real M → M.obj) (b c r : Real M) :
    FiniteSet (M:=M) (trim f h b c r) := by
  unfold trim; split
  · next t => exact t.2.1
  · exact finite_empty

theorem trim_mem {r : Real M} {z : M.obj} (u : M.mem z (trim f h b c r)) :
    ∃ x, z = degree x ∧ Fiber f b r (join c r) x := by
  unfold trim at u; split at u
  · next t => exact t.2.2 z u
  · exact (M.empty_spec _ u).elim

theorem trim_degree (f h : Real M → M.obj) (b c r : Real M) :
    ∀ z, M.mem z (trim f h b c r) → ∃ x : Real M, z = degree x := by
  intro z hz
  obtain ⟨x,e,_⟩ := trim_mem hz
  exact ⟨x,e⟩

theorem trim_nonempty (u : AE (Success f h b c)) :
    AE (fun r => trim f h b c r ≠ M.empty) :=
  (trim_ae u).mono (fun _ t => t.1.symm ▸ t.2.1)

/-- Even a single degree in a trimmed value determines the input. -/
theorem determines (hf : DMap f) {r s : Real M} {z : M.obj}
    (u : M.mem z (trim f h b c r)) (v : M.mem z (trim f h b c s)) :
    degree r = degree s := by
  obtain ⟨x,e,_,p,_⟩ := trim_mem u
  obtain ⟨y,k,_,q,_⟩ := trim_mem v
  exact p.symm.trans ((hf.2 x y (e.symm.trans k)).trans q)

theorem trim_atomless (hf : DMap f) (h : Real M → M.obj) (b c : Real M) (z : M.obj) :
    AE (fun r => ¬ M.mem z (trim f h b c r)) := by
  by_cases ex : ∃ r, M.mem z (trim f h b c r)
  · obtain ⟨s,t⟩ := ex
    exact (singleton_null s).mono (fun _ ne u => ne (determines hf u t))
  · let s : Real M := ⟨M.empty,fun _ u => (M.empty_spec _ u).elim⟩
    exact (singleton_null s).mono (fun r _ u => ex ⟨r,u⟩)

/-- For this field, every selected degree fails to compute the input.
    This is pointwise and uses exactly the base in the fiber. -/
theorem trim_failure (above : ∀ x, TLe b x → Failure f x)
    (h : Real M → M.obj) (c r x : Real M)
    (hx : M.mem (degree x) (trim f h b c r)) : ¬ TLe r x := by
  obtain ⟨y,e,hy,p,_⟩ := trim_mem hx
  exact fun u => above y hy r p (u.trans ((degree_eq _ _).mp e).1)

def CoreAt (M : Model.{u}) (K : M.obj) (h : Real M → M.obj) (r : Real M) :=
  M.sub K (h r) ∧ ∀ x : Real M, M.mem (degree x) (h r) →
    ¬ M.mem (degree x) K → TLe r x

/-- A unary degree-invariant event of membership for an actual field
    can be pushed back to the source cone, including negations. -/
theorem field_transfer (ht : DegreeValued f) (hp : Push f) (hh : DMap h)
    {P : M.obj → Prop} (d : ∀ {Γ : Type u} {A : Ctx M Γ} {v : Γ → M.obj},
      V A v → D A (fun a => P (v a))) :
    ∃ G, (∀ r, read M G (degree r) = h r) ∧
      (Cone (fun x => P (read M G (f x))) ↔ AE (fun r => P (h r))) := by
  obtain ⟨G,g,t⟩ := (dmap_iff _).mp hh
  have e (r : Real M) : read M G (degree r) = h r := by
    have u : M.atPair G (degree r) (h r) := (g _).mpr ⟨r,rfl⟩
    exact pick_spec u (fun _ o => t _ _ _ o u)
  have k := push_test ht hp (P:=fun z => P (read M G z))
    (d ((V.const G).rd (V.root M)))
  simp only [e] at k
  exact ⟨G,e,k⟩

theorem no_fixed_entry (ht : DegreeValued f) (hp : Push f) (hh : DMap h)
    {z : M.obj} (u : AE (fun r => ¬ M.mem z (h r))) (v : AE (fun r => M.mem z (h r))) :
    False := by
  obtain ⟨G,e,t⟩ := field_transfer ht hp hh
    (P:=fun a => ¬ M.mem z a) (fun d => ((V.const _).mem d).neg)
  obtain ⟨H,k,s⟩ := field_transfer ht hp hh
    (P:=fun a => M.mem z a) (fun d => (V.const _).mem d)
  obtain ⟨x,a,l⟩ := ((t.mpr u).both (s.mpr v)).some
  obtain ⟨r,p⟩ := ht x
  rw [p,e] at a
  rw [p,k] at l
  exact a l

theorem core_empty (hf : DMap f) (ht : DegreeValued f) (hp : Push f) (hh : DMap h)
    {K : M.obj} (v : AE (CoreAt M K (trim f h b c))) : K = M.empty := by
  apply M.ext
  intro z
  refine ⟨fun hz => False.elim ?_,fun hz => (M.empty_spec z hz).elim⟩
  exact no_fixed_entry ht hp (trim_dmap hf hh b c) (trim_atomless hf h b c z)
    (v.mono (fun _ w => w.1 z hz))

/-- A successful selector on the failure cone would refute even the
    existence of a core with the retained-degree condition. -/
theorem selector_excludes_core (hf : DMap f) (ht : DegreeValued f) (hp : Push f)
    (above : ∀ x, TLe b x → Failure f x) (hh : DMap h) (u : AE (Success f h b c)) :
    ¬ ∃ K, AE (CoreAt M K (trim f h b c)) := by
  rintro ⟨K,k⟩
  obtain rfl := core_empty hf ht hp hh k
  have empty : AE (fun r => trim f h b c r = M.empty) := by
    apply k.mono
    intro r hr
    apply M.ext
    intro z
    refine ⟨fun hz => ?_,fun hz => (M.empty_spec z hz).elim⟩
    obtain ⟨x,rfl⟩ := trim_degree f h b c r z hz
    exact Classical.byContradiction (fun hn =>
      trim_failure above h c r x hz (hr.2 x hz hn))
  have xy := trim_dmap hf hh b c
  obtain ⟨_,e,t⟩ := field_transfer ht hp xy (P:=fun a => a ≠ M.empty)
    (fun d => D.notEq (d.eq (V.const _)))
  obtain ⟨_,w,s⟩ := field_transfer ht hp xy (P:=fun a => a = M.empty)
    (fun d => d.eq (V.const _))
  obtain ⟨x,l,g⟩ := ((t.mpr (trim_nonempty u)).both (s.mpr empty)).some
  obtain ⟨r,er⟩ := ht x
  rw [er,e] at l
  rw [er,w] at g
  exact l g

end
end IU863
