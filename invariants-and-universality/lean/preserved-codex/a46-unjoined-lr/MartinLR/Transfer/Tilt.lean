import MartinLR.Transfer.Counting

/-! Exact finite calculations for the sign change. Write p=a/t,
1-p=b/t and δ=1/d. The two integer heights u,v have denominator td.
No logarithm, real square root or external choice of a denominator occurs. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open Counting
namespace Tilt
variable {a b t d u v : N M}

def Heights (a b t d u v : N M) :=
  (u = t*d + b ∧ v + a = t*d) ∨ (u + b = t*d ∧ v = t*d + a)

theorem balance (s : a+b=t) (h : Heights a b t d u v) :
    a*u + b*v = t*(t*d) ∧ d*(a*v+b*u) = u*v + a*b := by
  rcases h with ⟨f,g⟩|⟨f,g⟩ <;> constructor <;> grind

theorem bounded (s : a+b=t) (e : 2 ≤ d) (h : Heights a b t d u v) :
    t*d ≤ 2*u ∧ t*d ≤ 2*v ∧ 2*u ≤ 3*(t*d) ∧ 2*v ≤ 3*(t*d) := by
  have k : 2*(a+b) ≤ t*d := by
    rw [s,show 2*t=t*2 from times_comm _ _]
    exact monotone _ e
  have z := zle a
  have f := zle b
  have l : 2*(a+b) = a+a+(b+b) := by grind
  have m (x : N M) : 2*x=x+x := by grind
  have n (x : N M) : 3*x=x+x+x := by grind
  rw [l] at k
  rw [m,m,n]
  rcases h with ⟨p,q⟩|⟨p,q⟩ <;> grind

theorem pos (s : a+b=t) (q : 0 < t) (e : 2 ≤ d) (h : Heights a b t d u v) :
    0 < u ∧ 0 < v := by
  obtain ⟨i,j,_⟩ := bounded s e h
  have p : 0 < t*d := RR.Internal.Energy.positive_times q
    (tll (IU823FO.trans (next 0) (next _)) e)
  have z (x : N M) (g : t*d ≤ 2*x) : 0 < x := by
    rcases casesN x with rfl|⟨k,rfl⟩
    · have w : (2:N M)*0=0 := times_zero _
      rw [w] at g
      exact (nlt g p).elim
    exact ltS.mpr (zle _)
  exact ⟨z _ i,z _ j⟩

theorem product_bound (s : a+b=t) (e : 2 ≤ d) (h : Heights a b t d u v) :
    d*d*(a*b) ≤ u*v := by
  obtain ⟨i,j,_⟩ := bounded s e h
  have q : 4*(a*b) ≤ t*t := by
    rcases total a b with f|f
    · obtain ⟨y,z⟩ := apart f
      rw [plus_eq] at z
      have eq : t*t=4*(a*b)+y*y := by grind
      rw [eq]; exact leP _ _
    obtain ⟨y,z⟩ := apart (le_of_lt f)
    rw [plus_eq] at z
    have eq : t*t=4*(a*b)+y*y := by grind
    rw [eq]; exact leP _ _
  apply cancel_pos (t:=(4:N M)) (ltS.mpr (zle _))
  rw [show 4*(d*d*(a*b))=d*d*(4*(a*b)) by grind,show 4*(u*v)=2*u*(2*v) by grind]
  apply ll (monotone _ q)
  rw [show d*d*(t*t)=t*d*(t*d) by grind,show 2*u*(2*v)=2*v*(2*u) by grind]
  apply ll (monotone _ j)
  rw [show t*d*(2*v)=2*v*(t*d) by grind]
  exact monotone _ i

/-- For either sign the squared inverse density integral is
d(av+bu)/(uv). This yields the stronger bound 1+δ². -/
theorem inverse_square (s : a+b=t) (e : 2 ≤ d) (h : Heights a b t d u v) :
    d*d*(d*(a*v+b*u)) ≤ (d*d+1)*(u*v) := by
  rw [(balance s h).2,show d*d*(u*v+a*b)=d*d*(u*v)+d*d*(a*b) by grind,
    show (d*d+1)*(u*v)=d*d*(u*v)+u*v by grind]
  exact monoR _ (product_bound s e h)

variable {x y m c g : N M}

/-- Common input count m. The positive and negative E-indicators
have counts x,y. Every disagreement is counted by c. -/
theorem input_comparison (q : 0 < t) (s : a+b=t) (lo : t ≤ 4*a) (hi : 2*a ≤ t)
    (posMass : x*(t*t*d) = m*a*(t*d+b))
    (negMass : y*(t*t*d) + m*a*b = m*a*(t*d))
    (diff : x ≤ y+c) : 3*m ≤ 8*d*c := by
  obtain ⟨w,h⟩ := apart diff
  rw [plus_eq] at h
  have eq : t*t*(8*d*c) = m*(16*a*b) + 8*d*w*(t*t) := by grind
  apply cancel_pos (t:=t*t) (RR.Internal.Energy.positive_times q q)
  rw [eq,show t*t*(3*m)=m*(3*t*t) by grind]
  exact ll (monotone _ (quarter a b t s lo hi)) (leP _ _)

/-- Under the actual sign at most 3/2 times fair mass is charged to
a comparison event. This gives the manuscript's δ/4 lower bound. -/
theorem fair_comparison (q : 0 < t) (s : a+b=t) (lo : t ≤ 4*a) (hi : 2*a ≤ t)
    (posMass : x*(t*t*d) = m*a*(t*d+b))
    (negMass : y*(t*t*d) + m*a*b = m*a*(t*d))
    (diff : x ≤ y+c) (charge : 2*c ≤ 3*g) : m ≤ 4*d*g := by
  have z := input_comparison q s lo hi posMass negMass diff
  apply cancel_pos (t:=(3:N M)) (ltS.mpr (zle _))
  apply ll z
  rw [show 8*d*c=4*d*(2*c) by grind,show 3*(4*d*g)=4*d*(3*g) by grind]
  exact monotone _ charge

end Tilt
end MartinLR.Transfer

