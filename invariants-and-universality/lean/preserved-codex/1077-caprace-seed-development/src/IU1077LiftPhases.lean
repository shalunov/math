import IU1077CyclicPhases
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Straight

open Route
variable {x : E}

def Tracks (h : IsOfFinOrder x) (c : Form) :=
  ∀ e g, (c (panel e g) : ZMod (orderOf x)) = clock h e.dst g - clock h e.src g

theorem Tracks.integrate {h : IsOfFinOrder x} {c} (hc : Tracks h c)
    {u v} (p : Route u v) (g : E) :
    (integral c p g : ZMod (orderOf x)) = clock h v (g * weight p) - clock h u g := by
  induction p generalizing g with
  | stay => simp [integral,weight]
  | change v u => simp only [integral,weight,clock_shift h v g u.property,sub_self,Int.cast_zero]
  | go e => rw [integral,hc,weight,mul_one]
  | back e => rw [integral,Int.cast_neg,hc,weight,mul_one,neg_sub]
  | join p q ih ik =>
    rw [integral,Int.cast_add,ih,ik,weight,mul_assoc]
    abel

theorem Tracks.multiple {h : IsOfFinOrder x} {c} (hc : Tracks h c) (t : Tile) :
    (orderOf x : ℤ) ∣ curl c t := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,curl,Int.cast_sub,Int.cast_add,
    hc,hc,hc,Edge.src,Edge.dst,Edge.src,Edge.dst,Edge.src,Edge.dst]
  abel

theorem periodic_lift (h : IsOfFinOrder x) (hs : x ∈ Seed) :
    ∃ c, Tracks h c ∧ Periodic x c := by
  let _ : NeZero (orderOf x) := ⟨h.orderOf_pos.ne'⟩
  let c : Form := fun p => ((clock h p.1.dst p.2.out - clock h p.1.src p.2.out).val : ℤ)
  have he (e : Edge) (g : E) :
      c (panel e g) = ((clock h e.dst g - clock h e.src g).val : ℤ) := by
    let q : E ⧸ e.K := QuotientGroup.mk g
    have hu : q.out⁻¹*g ∈ e.K :=
      QuotientGroup.eq.mp (show (QuotientGroup.mk q.out : E ⧸ e.K) = q from Quotient.out_eq q)
    have hh (v : V) (hv : e.K ≤ v.K) : clock h v g = clock h v q.out := by
      simpa only [mul_inv_cancel_left] using clock_shift h v q.out (hv hu)
    rw [hh _ e.hi,hh _ e.lo]; rfl
  refine ⟨c,fun e g => ?_,fun e g => ?_⟩
  · rw [he,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [he,he,tick h hs,tick h hs,add_sub_add_right_eq_sub]

def translate (x : E) (p : Panel) : Panel := ⟨p.1,x • p.2⟩
def total (x : E) (c : Form) : Form :=
  fun p => ∑ j ∈ Finset.range (orderOf x), c (translate (x^j) p)

theorem total_at (x : E) (c : Form) (e g) :
    total x c (panel e g) = ∑ j ∈ Finset.range (orderOf x), c (panel e (x^j*g)) := rfl

theorem total_periodic (x : E) (c : Form) : Periodic x (total x c) := by
  intro e g
  have he := (Finset.sum_range_succ' (fun j => c (panel e (x^j*g))) (orderOf x)).symm.trans
    (Finset.sum_range_succ _ _)
  simp only [pow_succ,mul_assoc,pow_zero,one_mul,pow_orderOf_eq_one] at he
  rw [total_at,total_at]
  exact add_right_cancel he

theorem total_curl (x : E) (c : Form) (g i) :
    curl (total x c) (g,i) =
      ∑ j ∈ Finset.range (orderOf x), curl c (x^j*g,i) := by
  simp only [curl,total_at,Finset.sum_sub_distrib,Finset.sum_add_distrib]

end Straight

end
end IU1077.Cap.Development
