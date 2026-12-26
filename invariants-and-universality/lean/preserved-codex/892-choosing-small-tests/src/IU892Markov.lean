import IU892DoubleCount
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

section
open IU823FO
variable {M : Model.{u}}

def tri3 (a : N M) := plus a (plus a a)
def threshold (q b : N M) := S (tri3 (times q b))

theorem tri_times (a b : N M) : times (tri3 a) b = times a (tri3 b) := by
  simp only [tri3,times_plus,times_right]

theorem count_implies_markov {a b d n p t q : N M} (a0 : 0 < a) (n0 : 0 < n)
    (size : t ≤ tri3 a) (row : times d a ≤ times p b)
    (col : times p (threshold q b) ≤ times t n) : times d q < n := by
  have main : times (times d a) (threshold q b) ≤ times (times (tri3 a) n) b := by
    apply ll (times_le _ row)
    rw [times_rotate p]
    exact times_le _ (ll col (times_le _ size))
  refine (split_lt _ _).resolve_right fun nd => ?_
  have d0 : 0 < d := by
    rcases casesN d with rfl|⟨k,rfl⟩
    · rw [time_zero] at nd; exact (nlt nd n0).elim
    exact ltS.mpr (zle _)
  have u := ll main (times_le b (show times (tri3 a) n ≤ times (tri3 a) (times d q) by
    rw [times_comm (tri3 a),times_comm (tri3 a)]; exact times_le _ nd))
  rw [times_assoc (tri3 a),times_assoc d q,times_comm d (times q b),← times_assoc (tri3 a),
    tri_times,times_rotate a,times_comm a d] at u
  exact nlt u (by rw [times_comm (times d a),times_comm (times d a)]
                  exact times_lt (time_pos d0 a0) (next _))

theorem th_big {q b : N M} (q0 : 0 < q) : b ≤ threshold q b := by
  have y := times_le b (show (1 : N M) ≤ q from Sle.mpr q0)
  rw [times_one] at y
  exact ll y (ll (leP _ _) (.inr (next _)))
end

include hm hc in
theorem finite_markov {b d n q : N B} (n0 : 0 < n)
    (hF : Graph F w) (bor : ∀ i a, Get F i a → BorelSet a c w)
    (pos : Sub T n.v) (l : CardAs d.v T)
    (heavy : ∀ i a, i ∈ₘ T → Get F i a → PositiveAt mu a (1 : N B).v b.v)
    (point : ∀ y, y ∈ₘ c → ∃ K, (∀ i a, i ∈ₘ T → Get F i a → y ∈ₘ a → i ∈ₘ K) ∧
      ∃ p : N B, CardAs p.v K ∧ times p (threshold q b) ≤ n) :
    times d q < n := by
  obtain ⟨H,U,a,t,g⟩ := finite_samples Z hw hc hm n.ok hF bor
  have mass (i s : X) (hi : i ∈ₘ T) (e : Get H i s) :
      ∃ p : N B, CardAs p.v s ∧ a ≤ times p b := by
    obtain ⟨v,u⟩ := hF.2.1 i (hw.closed Z n.ok _ (pos _ hi))
    obtain ⟨p,hp,z⟩ := g.mass i v s u e
    refine ⟨p,hp,(IU823FO.total _ _).resolve_right fun t => z ?_⟩
    exact pos_le Z hw hm g.positive (by rw [times_one]; exact .inr t) (heavy _ _ hi u)
  obtain ⟨p,r,u⟩ := double_count Z hw g.rows g.finite g.inside pos l a b (threshold q b) mass (by
    intro x xu
    obtain ⟨y,yc,m⟩ := g.support x xu
    obtain ⟨K,k,r⟩ := point y yc
    refine ⟨K,?_,r⟩
    intro i s hi e xs
    obtain ⟨v,o⟩ := hF.2.1 i (hw.closed Z n.ok _ (pos _ hi))
    exact k i v hi o (m i v s o e xs))
  exact count_implies_markov g.positive n0 g.size r u

#check finite_markov
#print axioms finite_markov
end IU892Transfer
