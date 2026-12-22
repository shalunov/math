module
public import OpenTowerStep14
@[expose] public section
noncomputable section
open Set Function Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.OpenTower
variable {S A : Type} [CommRing A] (T : OpenTower S A)

theorem finite_cut {P : ℝ→Prop} {d : ℕ} (hi : Size P d) : {t|P t}.Finite := by
  by_contra hn
  obtain ⟨s,hs,eq⟩ := Set.Infinite.exists_subset_card_eq hn (d+1)
  have := hi s (fun _ ht=>hs ht)
  omega

theorem uniform_E (e) (h : A) (n : ℕ) (c : Fin n→A) :
    ∃K,∀x,(∃t∈T.dom x,T.E e h c x t≠0) →
      Size (fun t=>t∈T.dom x ∧ T.E e h c x t=0) K := by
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
    by_cases zero : ∀t∈T.dom x,T.v k x t=0
    · have eq (t) (ht:t∈T.dom x) : T.E e h c x t=0 ↔ T.E e h (rest e c) x t=0 := by
        rw [T.lost_anchor e h c x t (zero t ht)];simp [T.prefactor_ne]
      obtain ⟨t,ht,hn⟩ := ne
      intro s hs
      exact (old x ⟨t,ht,fun hr=>hn ((eq t ht).mpr hr)⟩ s (fun u hu=>⟨(hs u hu).1,(eq u (hs u hu).1).mp (hs u hu).2⟩)).trans (by omega)
    push Not at zero
    let exc := (finite_cut (anc x zero)).toFinset
    have atEx (t) (ht:t∈T.dom x) : t∉exc ↔ T.v k x t≠0 := by simp [exc,v,ht]
    have card : exc.card≤K := anc x zero exc (fun t ht=>by simpa [exc] using ht)
    let f := fun t=>T.E e h c x t/T.v k x t
    let g := fun t=>T.prefactor e h x t*T.E e h q x t/(T.v (T.H e h) x t*(T.v k x t)^2)
    have hd (t) (ht:t∈T.dom x) (hu:t∉exc) : HasDerivAt f (g t) t :=
      T.divided_deriv e h c x t ht ((atEx t ht).mp hu)
    have hz (t) (ht:t∈T.dom x) (hu:t∉exc) : T.E e h c x t=0 ↔ f t=0 := by simp [f,(atEx t ht).mp hu]
    by_cases nz : ∃t∈T.dom x,T.E e h q x t≠0
    · have dg : Size (fun t=>t∈T.dom x ∧ g t=0 ∧ t∉exc) D := by
        intro s hs;apply delta x nz s
        intro t hx
        obtain ⟨ht,hv,he⟩ := hs t hx
        have H := (div_eq_zero_iff.mp hv).resolve_right (mul_ne_zero (T.nonzero_H e h x t ht) (pow_ne_zero _ ((atEx t ht).mp he)))
        exact ⟨ht,(mul_eq_zero.mp H).resolve_left (T.prefactor_ne _ _ _ _)⟩
      exact (local_pole_rolle (T.convex x) exc hz hd dg).mono (by omega)
    push Not at nz
    have hd0 (t) (ht:t∈T.dom x) (hu:t∉exc) : HasDerivAt f 0 t := by simpa [g,nz t ht] using hd t ht hu
    exact (local_pole_constant (T.isOpen x) exc (local_no_interior (T.E_analytic e h c x) (T.convex x).isPreconnected ne) hz hd0).mono (by omega)

def extend (e : Bool) (h : A) : OpenTower S A[X] where
  dom := T.dom
  isOpen := T.isOpen
  convex := T.convex
  ev := T.extendEv e h
  den := C (T.H e h)
  D p := (T.polyD e h p).choose
  nonzero x t ht := by simpa only [extendEv,coe_eval₂RingHom,eval₂_C,v] using T.nonzero_H e h x t ht
  deriv p x t ht := by simpa only [extendEv,coe_eval₂RingHom,eval₂_C,v] using (T.polyD e h p).choose_spec x t ht
  analytic p x := by rw [T.expand];exact T.E_analytic e h _ x
  uniform p := by
    obtain ⟨K,H⟩ := T.uniform_E e h _ (coeffs p)
    exact ⟨K,fun x => by simp_rw [show ∀t,T.extendEv e h x t p=T.E e h (coeffs p) x t from congrFun (T.expand e h p x)];exact H x⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.OpenTower
end
