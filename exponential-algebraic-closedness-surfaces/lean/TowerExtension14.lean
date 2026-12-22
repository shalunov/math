module
public import TowerStep14
@[expose] public section
noncomputable section
open Set Function Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Tower
variable {S A:Type} [CommRing A] (T : Tower S A)

theorem uniform_E (e) (h : A) (n : ℕ) (c : Fin n→A) :
    ∃K,∀x,(∃t,T.E e h c x t≠0) → Size (fun t => T.E e h c x t=0) K := by
  classical
  induction n with
  | zero => exact ⟨0,fun x ne => by simp [E] at ne⟩
  | succ n ih =>
    let k := anchor e c
    let q := T.reduction e h c
    obtain ⟨A0,old⟩ := ih (rest e c)
    obtain ⟨D,delta⟩ := ih q
    obtain ⟨K,anc⟩ := T.uniform k
    refine ⟨A0+2*K+D+1,fun x ne => ?_⟩
    by_cases zero : ∀t,T.v k x t=0
    · have eq (t) : T.E e h c x t=0 ↔ T.E e h (rest e c) x t=0 := by
        rw [T.lost_anchor e h c x t (zero t)];simp [T.prefactor_ne]
      obtain ⟨t,ht⟩ := ne
      intro s hs
      exact (old x ⟨t,fun hr => ht ((eq t).mpr hr)⟩ s (fun u hu => (eq u).mp (hs u hu))).trans (by omega)
    push Not at zero
    let exc := (finite_zero (anc x zero)).toFinset
    have atEx (t) : t∉exc ↔ T.v k x t≠0 := by simp [exc,v]
    have card : exc.card≤K := anc x zero exc (fun t ht => by simpa [exc] using ht)
    let f := fun t => T.E e h c x t/T.v k x t
    let g := fun t => T.prefactor e h x t*T.E e h q x t/(T.v (T.H e h) x t*(T.v k x t)^2)
    have hd (t) (hu : t∉exc) : HasDerivAt f (g t) t := T.divided_deriv e h c x t ((atEx t).mp hu)
    have hz (t) (hu : t∉exc) : T.E e h c x t=0 ↔ f t=0 := by simp [f,(atEx t).mp hu]
    by_cases nz : ∃t,T.E e h q x t≠0
    · have dg : Size (fun t => g t=0 ∧ t∉exc) D := by
        intro s hs;apply delta x nz s
        intro t ht
        obtain ⟨hv,he⟩ := hs t ht
        have H := (div_eq_zero_iff.mp hv).resolve_right (mul_ne_zero (T.nonzero_H e h x t) (pow_ne_zero _ ((atEx t).mp he)))
        exact (mul_eq_zero.mp H).resolve_left (T.prefactor_ne _ _ _ _)
      exact (pole_rolle exc hz hd dg).mono (by omega)
    push Not at nz
    have hd0 (t) (hu : t∉exc) : HasDerivAt f 0 t := by simpa [g,nz] using hd t hu
    exact (pole_constant exc (no_interior (T.E_analytic e h c x) ne) hz hd0).mono (by omega)

/-- Either composition, even with an arbitrary previously constructed function
as argument, preserves the whole analytic/differential/finite-fibre invariant. -/
def extend (e : Bool) (h : A) : Tower S A[X] where
  ev := T.extendEv e h
  den := C (T.H e h)
  D p := (T.polyD e h p).choose
  nonzero x t := by simpa only [extendEv,coe_eval₂RingHom,eval₂_C,v] using T.nonzero_H e h x t
  deriv p x t := by simpa only [extendEv,coe_eval₂RingHom,eval₂_C,v] using (T.polyD e h p).choose_spec x t
  analytic p x := by rw [T.expand];exact T.E_analytic e h _ x
  uniform p := by
    obtain ⟨K,H⟩ := T.uniform_E e h _ (coeffs p)
    exact ⟨K,fun x => by simp_rw [show ∀t,T.extendEv e h x t p=T.E e h (coeffs p) x t from congrFun (T.expand e h p x)];exact H x⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Tower
end
