module
public import ArctanDrift14
@[expose] public section
noncomputable section
open Set Function Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff

def arctanBound : ℕ→ℕ→ℕ
  | 0,_ => 0
  | n+1,d => arctanBound n d + 2*d+arctanBound n (2*d+2)+1

/-- Real first-coefficient-parameter uniformity for *every* bivariate
polynomial cut P(t,arctan t), on the whole unbounded real line.
The finite format is independent of the individual polynomial and includes
all identities/cancellations and exceptional poles of the Rolle quotient. -/
theorem apoly_uniform (n d : ℕ) (c : Fin n→ℝ[X]) (hc : ∀i,(c i).natDegree≤d)
    (hn : ∃t,apoly c t≠0) : Size (fun t => apoly c t=0) (arctanBound n d) := by
  classical
  induction n generalizing d with
  | zero => simp [apoly] at hn
  | succ n ih =>
    let k := c (Fin.last n)
    by_cases z : k=0
    · let q := fun i : Fin n => c i.castSucc
      have eq : apoly c=apoly q := by
        funext t
        rw [apoly,Fin.sum_univ_castSucc]
        simp [show c (Fin.last n)=0 from z,q,apoly]
      rw [eq] at hn ⊢
      exact (ih d q (fun i => hc i.castSucc) hn).mono (by rw [show arctanBound (n+1) d = arctanBound n d+2*d+arctanBound n (2*d+2)+1 from rfl];omega)
    let E := k.roots.toFinset
    have hp (t) : t∉E ↔ k.eval t≠0 := by simp [E,Polynomial.mem_roots z,IsRoot]
    have ed : E.card≤d := ((Multiset.toFinset_card_le k.roots).trans k.card_roots').trans (hc _)
    let q := reduceA c
    let f := fun t => apoly c t/k.eval t
    let g := fun t => apoly q t/((1+t^2)*(k.eval t)^2)
    have hz (t) (h : t∉E) : apoly c t=0 ↔ f t=0 := by simp [f,(hp t).mp h]
    have hd (t) (h : t∉E) : HasDerivAt f (g t) t := reduce_deriv c ((hp t).mp h)
    by_cases hq : ∃t,apoly q t≠0
    · have qsize := ih (2*d+2) q (reduce_degree c hc) hq
      have dg : Size (fun t => g t=0 ∧ t∉E) (arctanBound n (2*d+2)) := by
        intro s hs;apply qsize s
        intro t ht
        obtain ⟨eq,he⟩ := hs t ht
        have nn : (1+t^2)*(k.eval t)^2≠0 := mul_ne_zero (by positivity) (pow_ne_zero _ ((hp t).mp he))
        exact (div_eq_zero_iff.mp eq).resolve_right nn
      exact (pole_rolle E hz hd dg).mono (by rw [show arctanBound (n+1) d = arctanBound n d+2*d+arctanBound n (2*d+2)+1 from rfl];omega)
    push Not at hq
    have hd0 (t) (h : t∉E) : HasDerivAt f 0 t := by simpa [g,hq] using hd t h
    exact (pole_constant E (no_interior (apoly_analytic c) hn) hz hd0).mono (by rw [show arctanBound (n+1) d = arctanBound n d+2*d+arctanBound n (2*d+2)+1 from rfl];omega)

theorem apoly_empty_interior (n d : ℕ) (c : Fin n→ℝ[X]) (hc : ∀i,(c i).natDegree≤d)
    (he : interior {t | apoly c t=0}=∅) : Size (fun t => apoly c t=0) (arctanBound n d) := by
  apply apoly_uniform n d c hc
  by_contra! h
  have e : {t | apoly c t=0}=univ := eq_univ_of_forall h
  simp [e] at he
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
