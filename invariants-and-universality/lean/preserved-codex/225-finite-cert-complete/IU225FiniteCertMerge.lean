import IU225FiniteCertSound

open IU16410 IU823FO Classical
open IU823FO.Machine IU225.PackedProgram IU225.FiniteCert
noncomputable section
namespace IU225.FiniteCert
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 4700

/-- Extending a table means keeping every known answer. Auxiliary proof
words need only be retained in the row from which the answer was taken. -/
def Extends (w v : N M) :=
  ∀ j i y, Known w j i y → Known v j i y

theorem Extends.trans {w v u : N M} (h : Extends w v) (k : Extends v u) : Extends w u :=
  fun j i y e => k j i y (h j i y e)

theorem Extends.ready {w v j i : N M} (h : Extends w v) (e : Ready w j i) :
    Ready v j i :=
  known_ready (h _ _ _ (known_value e))

theorem Extends.value_eq {w v j i : N M} (h : Extends w v) (e : Ready w j i) :
    value w j i = value v j i :=
  (known_value_eq (h _ _ _ (known_value e))).symm

theorem Rule.mono {o : Fn M} {r w v k i y u : N M}
    (h : Rule o r w k i y u) (e : Extends w v) : Rule o r v k i y u := by
  rcases h with ha|ha|ha|⟨t,b,c,d⟩|⟨t,b,c,d⟩|⟨t,b,c,d⟩|⟨t,b,c,d⟩|
    ⟨t,b,c,d,f⟩|⟨t,b,c,d,f,g⟩|⟨t,b,c,d,f,g,p⟩|⟨t,b,c,d,f,g,p,q⟩
  · exact .inl ha
  · exact .inr (.inl ha)
  · exact .inr (.inr (.inl ha))
  · exact .inr (.inr (.inr (.inl ⟨t,b,e.ready c,d.trans (congrArg S (e.value_eq c))⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨t,b,e.ready c,d.trans (congrArg lo (e.value_eq c))⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨t,b,e.ready c,d.trans (congrArg hi (e.value_eq c))⟩)))))
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨t,b,e _ _ _ c,?_⟩))))))
    intro a ha
    obtain ⟨h,n⟩ := d a ha
    exact ⟨e.ready h,fun z => n ((e.value_eq h).trans z)⟩
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨t,b,c,e.ready d,?_⟩)))))))
    exact (e.value_eq d) ▸ e _ _ _ f
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨t,b,c,e.ready d,e.ready f,?_⟩))))))))
    rw [← e.value_eq d,← e.value_eq f]
    exact g
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨t,b,c,d,e _ _ _ f,g,fun a ha => e _ _ _ (p a ha)⟩)))))))))
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨t,b,c,d,e.ready f,e.ready g,e.ready p,?_⟩)))))))))
    rw [← e.value_eq f,← e.value_eq g,← e.value_eq p]
    exact q

def lookup (w a : N M) := if a < lo w then look w a else 0

theorem cell_is_lookup (w j i : N M) : cell w j i = lookup w (cp j i) := rfl

theorem lookup_present {w a : N M} (h : lo (lookup w a) ≠ 0) :
    a < lo w := by
  apply Classical.byContradiction
  intro z
  exact h (by unfold lookup; rw [ite_eq_right z,lo_zero])

theorem lookup_num {Γ : Type u} {A : Ctx M Γ} {w a : Γ → N M}
    (hw : Num A w) (ha : Num A a) : Num A (fun p => lookup (w p) (a p)) :=
  Num.cond (ha.lt hw.lo) (Num.look hw ha) (Num.const _)

def combine (w v : N M) :=
  tab (plus (lo w) (lo v)) (fun a => if lo (lookup w a) = 0 then lookup v a else lookup w a)

theorem combine_len (w v : N M) : lo (combine w v) = plus (lo w) (lo v) :=
  lo_tab _ _

theorem combine_read {w v a : N M} (h : a < lo (combine w v)) :
    lookup (combine w v) a = if lo (lookup w a) = 0 then lookup v a else lookup w a := by
  rw [lookup,ite_eq_left h]
  apply look_tab
  apply graph_exists
  apply Num.cond
  · exact (lookup_num (Num.const w) (Num.norm (V.root M))).lo.eq (Num.const 0)
  · exact lookup_num (Num.const v) (Num.norm (V.root M))
  · exact lookup_num (Num.const w) (Num.norm (V.root M))
  rw [← combine_len]
  exact h

theorem combine_extends_left (w v : N M) : Extends w (combine w v) := by
  intro j i y e
  have nz : lo (lookup w (cp j i)) ≠ 0 := known_ready e
  have inside : cp j i < lo (combine w v) := by
    rw [combine_len]
    exact tll (lookup_present nz) (leP _ _)
  change lo (lookup (combine w v) (cp j i)) = S y
  rw [combine_read inside,ite_eq_right nz]
  exact e

theorem combine_extends_right {o : Fn M} {c w v : N M}
    (hw : Valid o c w) (hv : Valid o c v) : Extends v (combine w v) := by
  intro j i y e
  have nz : lo (lookup v (cp j i)) ≠ 0 := known_ready e
  have inside : cp j i < lo (combine w v) := by
    rw [combine_len]
    exact tll (lookup_present nz) (leQ _ _)
  by_cases a : lo (lookup w (cp j i)) = 0
  · change lo (lookup (combine w v) (cp j i)) = S y
    rw [combine_read inside,ite_eq_left a]
    exact e
  · have h := known_value (w := w) (j := j) (i := i) a
    have eq := valid_outputs_unique hw hv h e
    exact combine_extends_left _ _ _ _ _ (eq ▸ h)

theorem merge_valid {o : Fn M} {c w v : N M} (hw : Valid o c w) (hv : Valid o c v) :
    Valid o c (combine w v) := by
  intro a ha z
  have e : look (combine w v) a =
      if lo (lookup w a) = 0 then lookup v a else lookup w a := by
    simpa only [lookup,ite_eq_left ha] using combine_read ha
  rw [e] at z ⊢
  by_cases b : lo (lookup w a) = 0
  · rw [ite_eq_left b] at z ⊢
    have p := lookup_present z
    rw [lookup,ite_eq_left p] at z ⊢
    obtain ⟨bound,rule⟩ := hv a p z
    exact ⟨bound,rule.mono (combine_extends_right hw hv)⟩
  · rw [ite_eq_right b] at z ⊢
    have p := lookup_present z
    rw [lookup,ite_eq_left p] at z ⊢
    obtain ⟨bound,rule⟩ := hw a p z
    exact ⟨bound,rule.mono (combine_extends_left w v)⟩

theorem empty_valid (o : Fn M) (c : N M) : Valid o c 0 := by
  intro a ha
  rw [lo_zero] at ha
  exact (lt0 _ ha).elim

def insertCell (w k i y t : N M) :=
  tab (plus (lo w) (S (cp k i))) (fun a => if a = cp k i then cp (S y) t else lookup w a)

theorem inserted_len (w k i y t : N M) : lo (insertCell w k i y t) = plus (lo w) (S (cp k i)) :=
  lo_tab _ _

theorem inserted_read {w k i y t a : N M} (h : a < lo (insertCell w k i y t)) :
    lookup (insertCell w k i y t) a = if a = cp k i then cp (S y) t else lookup w a := by
  rw [lookup,ite_eq_left h]
  apply look_tab
  · apply graph_exists
    apply Num.cond
    · exact (Num.norm (V.root M)).eq (Num.const (cp k i))
    · exact Num.const _
    · exact lookup_num (Num.const w) (Num.norm (V.root M))
  · rw [← inserted_len]
    exact h

theorem inserted_known (w k i y t : N M) : Known (insertCell w k i y t) k i y := by
  have inside : cp k i < lo (insertCell w k i y t) := by
    rw [inserted_len]
    exact tll (next _) (leQ _ _)
  change lo (lookup (insertCell w k i y t) (cp k i)) = S y
  rw [inserted_read inside,ite_eq_left rfl,lo_cp]

theorem inserted_extends {w k i y t : N M} (empty : ¬ Ready w k i) :
    Extends w (insertCell w k i y t) := by
  intro j b z known
  have good : lo (lookup w (cp j b)) ≠ 0 := known_ready known
  have different : cp j b ≠ cp k i := by
    intro e
    rw [e] at good
    exact empty good
  have inside : cp j b < lo (insertCell w k i y t) := by
    rw [inserted_len]
    exact tll (lookup_present good) (leP _ _)
  change lo (lookup (insertCell w k i y t) (cp j b)) = S z
  rw [inserted_read inside,ite_eq_right different]
  exact known

theorem inserted_valid {o : Fn M} {c w k i y t : N M}
    (h : Valid o c w) (empty : ¬ Ready w k i) (hk : k < lengthOf c)
    (rule : Rule o (instruction c k) w k i y t) : Valid o c (insertCell w k i y t) := by
  intro a ha z
  have e : look (insertCell w k i y t) a =
      if a = cp k i then cp (S y) t else lookup w a := by
    simpa only [lookup,ite_eq_left ha] using inserted_read ha
  rw [e] at z ⊢
  by_cases b : a = cp k i
  · subst a
    simp only [ite_true,lo_cp,hi_cp,pred_s]
    exact ⟨hk,rule.mono (inserted_extends empty)⟩
  · rw [ite_eq_right b] at z ⊢
    have p := lookup_present z
    rw [lookup,ite_eq_left p] at z ⊢
    obtain ⟨bound,rw0⟩ := h a p z
    exact ⟨bound,rw0.mono (inserted_extends empty)⟩

theorem tests_definable {o : Fn M} {p : N M → Prop}
    (h : Tests o p) {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} (hi : Num A i) :
    D A (fun a => p (i a)) := by
  obtain ⟨x,e⟩ := h.1.repr
  refine ((Num.val (V.const x) hi).eq (Num.const 0)).congr ?_
  intro a
  rw [← e]
  by_cases q : p (i a) <;> simp [q,nz]

theorem valid_d {o : Fn M} (ho : Inside o) {Γ : Type u} {A : Ctx M Γ}
    {c w : Γ → N M} (hc : Num A c) (hw : Num A w) :
    D A (fun a => Valid o (c a) (w a)) := by
  have z := tests_valid ho (c := lo) (w := hi) Computes.ident.left Computes.ident.right
  exact (tests_definable z (hc.cp hw)).congr (fun a => by rw [lo_cp,hi_cp])

private theorem pair_map {Γ : Type u} {A : Ctx M Γ} {f g : Γ → M.obj}
    (hf : A.var f) (hg : A.var g) :
    A.Map (base M).up (fun x => (f x,g x)) := by
  rintro q (e|⟨s,e,d⟩)
  · subst q; exact hg
  rcases e with rfl|⟨a,rfl⟩
  · subst q; exact hf
  · subst q; exact A.param a

/-- Simultaneously obtain a certified table for an internal finite
family of definable, extension-stable requests. -/
theorem merge_finite {o : Fn M} (ho : Inside o) {c : N M}
    {p : N M → N M → Prop}
    (pd : D (base M).up (fun a => p (asN M a.1) (asN M a.2)))
    (grow : ∀ i w v, Extends w v → p i w → p i v)
    (n : N M) (h : ∀ i, i < n → ∃ w, Valid o c w ∧ p i w) :
    ∃ w, Valid o c w ∧ ∀ i, i < n → p i w := by
  suffices ∀ n : N M, (∀ i, i < n → ∃ w, Valid o c w ∧ p i w) →
    ∃ w, Valid o c w ∧ ∀ i, i < n → p i w from this n h
  intro n
  apply D.ind (r := fun n => (∀ i, i < n → ∃ w, Valid o c w ∧ p i w) →
      ∃ w, Valid o c w ∧ ∀ i, i < n → p i w) _ _ _ n
  · apply D.imp
    · apply D.allN; apply D.imp; · fd
      apply D.exN; apply D.and
      · exact valid_d ho (Num.const _) (Num.norm (V.last _))
      · exact pd.pull (pair_map (A := (base M).up.up)
          (.inr ⟨_,.inl rfl,rfl⟩) (.inl rfl))
    · apply D.exN; apply D.and
      · exact valid_d ho (Num.const _) (Num.norm (V.last _))
      · apply D.allN; apply D.imp; · fd
        exact pd.pull (pair_map (A := (base M).up.up)
          (.inl rfl) (.inr ⟨_,.inl rfl,rfl⟩))
  · exact fun _ => ⟨0,empty_valid o c,fun i hi => (lt0 i hi).elim⟩
  · intro k ih hk
    obtain ⟨w,hw,pw⟩ := ih (fun i hi => hk i (ltS.mpr (Or.inr hi)))
    obtain ⟨v,hv,pv⟩ := hk k (next k)
    refine ⟨combine w v,merge_valid hw hv,fun i hi => ?_⟩
    rcases ltS.mp hi with rfl|hi
    · exact grow _ _ _ (combine_extends_right hw hv) pv
    · exact grow _ _ _ (combine_extends_left _ _) (pw _ hi)

end IU225.FiniteCert
