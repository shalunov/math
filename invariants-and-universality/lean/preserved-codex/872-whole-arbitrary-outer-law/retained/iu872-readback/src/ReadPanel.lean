import ReadCap

/-! A clopen move is a natural number coding a truth table on a
whole internal prefix level. No external finite list is used. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

def Label (n x i : V) :=
  (∃ w, M.App (h.brPow M.zero).g n w ∧ M.E i w) ∧ h.DigitsRel M.zero x n i

theorem label_exists (hn : M.E n M.N) (hx : M.E x h.tape) :
    ∃ i, M.E i M.N ∧ h.Label n x i := by
  let a : BN M := ⟨n,hn⟩
  obtain ⟨c,fc,cx⟩ := h.dyadic_restrict (h.nat_props hn).1 (h.space_iff.mp hx)
  obtain ⟨j,hj,dig,_⟩ := h.digit_bound M.zero a c fc
  exact ⟨_,j.property,⟨_,(h.brPow M.zero).app a,hj⟩,
    (h.digits_rel _ _ a j).mpr fun i hi => cx _ (dig i hi)⟩

theorem label_same (hx : M.E x h.tape) (hy : M.E y h.tape)
    (e : h.Label n x i) (f : h.Label n y i) : M.Same n x y := by
  intro j hj v
  obtain ⟨l,b,d,p,xb⟩ := e.2 j hj
  obtain ⟨l',b',d',p',yb⟩ := f.2 j hj
  obtain rfl := h.enc_val d d'
  obtain rfl := h.app_unique (h.brDigit M.zero).rt.1 p p'
  exact ⟨fun a => h.app_unique (h.space_iff.mp hx) xb a ▸ yb,
    fun a => h.app_unique (h.space_iff.mp hy) yb a ▸ xb⟩

def Panel (j B : V) := ∃ n k, M.Enc h.pairTable n k j ∧ ∀ t,
  M.E t B ↔ M.E t h.tape ∧ ∃ i l, h.Label n t i ∧ M.Enc h.pairTable k i l ∧
    M.App (h.brDigit M.zero).g l (M.succ M.zero)

theorem panel_eq (e : h.Panel j A) (f : h.Panel j B) : A = B := by
  obtain ⟨n,k,c,ea⟩ := e
  obtain ⟨m,l,d,eb⟩ := f
  obtain ⟨rfl,rfl⟩ := h.enc_inj c d
  exact h.ext fun _ => (ea _).trans (eb _).symm

def Window (n B : V) := M.Sub B h.tape ∧
  ∀ t, M.E t B → ∀ u, M.E u h.tape → M.Same n t u → M.E u B

theorem window_open (hn : M.E n M.N) (win : h.Window n B) : h.CapOpen B := by
  refine ⟨win.1,?_⟩
  intro t ht
  have e := win.1 _ ht
  obtain ⟨p,fp,pt⟩ := h.dyadic_restrict (h.nat_props hn).1 (h.space_iff.mp e)
  exact ⟨n,p,hn,fp,pt,fun u hu pu => win.2 t ht u hu (h.use_prefix_same e hu fp pt pu)⟩

theorem panel_exists (hn : M.E n M.N) (win : h.Window n B) :
    ∃ j, M.E j M.N ∧ h.Panel j B := by
  let a : BN M := ⟨n,hn⟩
  let w := h.brPow M.zero a
  let R := fun i => ∃ t, M.E t B ∧ h.Label n t i
  let P' := fun i v => (R i ∧ v = M.succ M.zero) ∨ (¬ R i ∧ v = M.zero)
  have tot (i) (_ : M.E i w.val) : ∃ v, M.E v M.two ∧ P' i v ∧ ∀ u, M.E u M.two → P' i u → u = v := by
    by_cases e : R i
    · exact ⟨_,h.one_bit,.inl ⟨e,rfl⟩,fun _ _ q => (q.resolve_right fun b => b.1 e).2⟩
    · exact ⟨_,h.zero_bit,.inr ⟨e,rfl⟩,fun _ _ q => (q.resolve_left fun b => e b.1).2⟩
  obtain ⟨g,fg,eg⟩ := h.function w.val M.two P' (by unfold P' R Label DigitsRel Enc; zf_form) tot
  obtain ⟨k,_,digits,_⟩ := h.digit_bound M.zero w _ fg
  have digit := (h.digits_rel _ _ w k).mpr digits
  have idx {t i} (lab : h.Label n t i) : M.E i w.val := by
    obtain ⟨b,e,hb⟩ := lab.1
    exact h.app_unique (h.brPow M.zero).rt.1 e ((h.brPow M.zero).app a) ▸ hb
  refine ⟨_,(h.bp a k).property,n,k.val,h.benc a k,?_⟩
  intro t
  constructor
  · intro tb
    obtain ⟨i,_,lab⟩ := h.label_exists hn (win.1 _ tb)
    obtain ⟨l,v,e,d,gv⟩ := digit i (idx lab)
    have gv' := (eg i _).mpr ⟨idx lab,h.one_bit,.inl ⟨⟨t,tb,lab⟩,rfl⟩⟩
    exact ⟨win.1 _ tb,i,l,lab,e,h.app_unique fg gv gv' ▸ d⟩
  · rintro ⟨ht,i,l,lab,e,d⟩
    obtain ⟨l',v,e',d',gv⟩ := digit i (idx lab)
    obtain rfl := h.enc_val e e'
    have one := h.app_unique (h.brDigit M.zero).rt.1 d' d
    obtain ⟨⟨u,ub,lab'⟩,_⟩ := ((eg _ _).mp gv).2.2.resolve_right
      (fun p => h.succ_ne_zero (one.symm.trans p.2))
    exact win.2 u ub t ht (h.label_same (win.1 _ ub) ht lab' lab)

end
end IU872.ZF.Ops.Model

