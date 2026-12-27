import IU885Totals
import IU885Floor

/-! Transfer the integer imbalance bound back to the original rounded cuts.
Capped H x y is the comparison 2 H y ≤ (H + 1) x on their lower tests. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open IU822Internal.Fair (Q)
variable {x y : M} {H K d s N a t : Amount M}

def Capped (H x y : M) := ∀ a b, edge y a b → ∃ c z r w,
  IU845.Mul ωₘ H a c ∧ IU845.Add ωₘ c c z ∧ IU845.Mul ωₘ H b r ∧
  IU845.Add ωₘ r b w ∧ edge x z w

noncomputable def scale (H : Amount M) (p : Price M) : Price M :=
  ⟨H*p.a+H*p.a,H*p.b+p.b,add_pos_of_nonneg_of_pos (H*p.b).nonneg p.pos⟩

theorem scale_mono {r v : Price M} (l : r ≤ v) : scale H r ≤ scale H v := by
  change (H*r.a+H*r.a)*(H*v.b+v.b) ≤ (H*v.a+H*v.a)*(H*r.b+r.b)
  calc
    _ = (2*H*(H+1))*(r.a*v.b) := by ring
    _ ≤ (2*H*(H+1))*(v.a*r.b) := mul_le_mul_of_nonneg_left ((Q.le_iff _ _).mp l)
      (2*H*(H+1)).nonneg
    _ = _ := by ring

theorem capped_iff (u : IU845.UnitCut ωₘ y) :
    Capped H.val x y ↔ ∀ r : Price M, code r ∈ₘ y → code (scale H r) ∈ₘ x := by
  constructor
  · intro h r e
    obtain ⟨c,z,t',w,m,n,p,q,b⟩ := h r.a.val r.b.val (edge_iff.mpr e)
    obtain rfl := mul_at.mp m
    obtain rfl := add_at.mp n
    obtain rfl := mul_at.mp p
    obtain rfl := add_at.mp q
    exact edge_iff.mp b
  intro h a b t'
  obtain ⟨r,e,_⟩ := frac822 (u.1 _ (edge_iff.mp t'))
  obtain ⟨rfl,rfl⟩ := op_inj e
  exact ⟨_,_,_,_,mul_at.mpr rfl,add_at.mpr rfl,mul_at.mpr rfl,add_at.mpr rfl,
    edge_iff.mpr (h r (edge_iff.mp t'))⟩

theorem scale_bound (p : 0 < d) (g : Price M) (b : Amount M)
    (e : d = (2*H*K)*s) (v : 2*a ≤ b+2*s) (l : b*g.b ≤ g.a*d)
    (k : g.b ≤ g.a*K) : scale H ⟨a,d,p⟩ ≤ g := by
  change (H*a+H*a)*g.b ≤ g.a*(H*d+d)
  calc
    _ = H*(2*a)*g.b := by ring
    _ ≤ H*(b+2*s)*g.b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v H.nonneg)
      g.b.nonneg
    _ = H*(b*g.b)+(2*H*s)*g.b := by ring
    _ ≤ H*(g.a*d)+(2*H*s)*(g.a*K) :=
      add_le_add (mul_le_mul_of_nonneg_left l H.nonneg) (mul_le_mul_of_nonneg_left k (2*H*s).nonneg)
    _ = _ := by rw [e]; ring

theorem conditional (u : IU845.UnitCut ωₘ x) (v : IU845.UnitCut ωₘ y)
    (p : 0 < d) (k : 0 < K) (g : edge x (1 : Amount M).val K.val)
    (e : d = (2*H*K)*s) (q : N ≤ s) (w : 2*a ≤ t+s)
    (r : Approx x p t N) (f : ¬code (⟨a,d,p⟩ : Price M) ∈ₘ y) :
    Capped H.val x y := by
  obtain ⟨_,b,i,j⟩ := r
  have bnd : 2*a ≤ b+2*s := by
    rw [two_mul s,←add_assoc]
    exact w.trans (add_le_add (j.trans (add_le_add le_rfl q)) le_rfl)
  let l : Price M := ⟨1,K,k⟩
  let z : Price M := ⟨b,d,p⟩
  have good : ∃ c : Price M, code c ∈ₘ x ∧ z ≤ c ∧ l ≤ c := by
    rcases Q.total z l with t'|t'
    · exact ⟨l,edge_iff.mp g,t',le_rfl⟩
    by_cases m : z ≤ l
    · exact ⟨l,edge_iff.mp g,m,le_rfl⟩
    rcases i with rfl|a'
    · have zz : z ≤ l := by
        change 0*K ≤ 1*d
        rw [zero_mul]
        exact (1*d).nonneg
      exact (m zz).elim
    · exact ⟨z,a',le_rfl,t'⟩
  obtain ⟨c,h,m,n⟩ := good
  have l' : c.b ≤ c.a*K := by
    change 1*c.b ≤ c.a*K at n
    simpa only [one_mul] using n
  refine (capped_iff v).mpr (fun t' hl => price_down u h
    (le_trans (scale_mono ?_) (scale_bound p c b e bnd m l')))
  exact Q.not_lt.mp (fun h' => f (price_down v hl h'.le))

theorem approx_le (u : IU845.UnitCut ωₘ x) (p : 0 < d) (r : Approx x p t N) :
    t ≤ d + N := by
  obtain ⟨_,b,w,j⟩ := r
  refine j.trans (add_le_add ?_ le_rfl)
  rcases w with rfl|v
  · exact p.le
  · exact (show b < d from (lt_one _).mp (price_small u v)).le

