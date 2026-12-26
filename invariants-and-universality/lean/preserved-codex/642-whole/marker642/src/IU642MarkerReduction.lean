import IU642MarkerMass

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}

/-- An integer cross-product bound for one direction of the cumulative
error with 1/q of the unit budget reserved for the remaining stages. -/
def Credit (x y d q : N M) := x*q + d ≤ y*q + d*q

theorem credit_step {p a b d u v z f g t q : N M} (hp : 0 < p)
    (h : Credit a b d q)
    (hu : u*p = a*t + f*p) (hv : v*p = b*t + g*p) (hz : z*p = d*t)
    (add : f*(q+q) ≤ g*(q+q) + z) :
    Credit u v z (q+q) := by
  unfold Credit at h ⊢
  apply (mul_le_mul_iff_left₀ hp).mp
  apply (add_le_add_iff_left (z*p)).mp
  calc
    _ = (u*p)*(q+q) + (z*p + z*p) := by ring
    _ = (a*q+d)*(t+t) + (f*(q+q))*p := by rw [hu,hz]; ring
    _ ≤ (b*q+d*q)*(t+t) + (g*(q+q)+z)*p := add_le_add (mulMono h _) (mulMono add _)
    _ = (b*t+g*p)*(q+q) + d*t*(q+q) + z*p := by ring
    _ = _ := by rw [← hv,← hz]; ring

theorem credit_zero {q : N M} (h : 0 < q) : Credit 0 0 1 q := by
  simpa [Credit] using (show 1 ≤ q from Sle.mpr h)

theorem credit_bound {a b d q : N M} (h : Credit a b d q) (hq : 0 < q) :
    a ≤ b + d := by
  apply (mul_le_mul_iff_left₀ hq).mp
  rw [add_mul]
  exact ll (leP _ _) h

def Approx (x y u v : Real M) (n r : N M) :=
  Credit (num x y n * fac r) (num u v r * fac n) (fac n * fac r) (pow2 (S n)) ∧
  Credit (num u v r * fac n) (num x y n * fac r) (fac n * fac r) (pow2 (S n))

theorem local_cost {m : Fn M} {x y u v : Real M} {n : N M} (acc : Accuracy m n x y u v) :
    let r := m (S n)
    let a := delta x y n * fac r
    let b := band u v (m n) r * fac (S n)
    let q := pow2 (S (S n))
    (a*q ≤ b*q + fac (S n)*fac r) ∧ (b*q ≤ a*q + fac (S n)*fac r) := by
  intro r a b q
  have eq :
      (if bit x n = bit y n then 0 else fac r * q) * fac n = a*q := by
    dsimp [a,delta]
    split <;> ring
  have side : (band u v (m n) r * S n * q) * fac n = b*q := by
    dsimp [b]; rw [facS]; ring
  have more : fac r * S n * fac n = fac (S n)*fac r := by rw [facS]; ring
  unfold Accuracy at acc
  simp only [mulDef,plusDef] at acc
  have le := mulMono (le_of_lt acc.2) (fac n)
  have ge := mulMono (le_of_lt acc.1) (fac n)
  simp only [mulDef,add_mul] at le ge
  rw [eq,side,more] at le ge
  exact ⟨le,ge⟩

theorem approx_step {m : Fn M} {x y u v : Real M} {n : N M}
    (inc : m n ≤ m (S n)) (acc : Accuracy m n x y u v) (ih : Approx x y u v n (m n)) :
    Approx x y u v (S n) (m (S n)) := by
  let l := m n
  let r := m (S n)
  let t := fac r * S n
  have hx : num x y (S n) * fac r * fac l =
      num x y n * fac l * t + delta x y n * fac r * fac l := by
    dsimp [t]; rw [numStep]; ring
  have hu : num u v r * fac (S n) * fac l =
      num u v l * fac n * t + band u v l r * fac (S n) * fac l := by
    rw [mul_right_comm,bandSplit u v inc,facS]
    dsimp [t,l,r]; ring
  have hz : fac (S n) * fac r * fac l = fac n * fac l * t := by
    dsimp [t]; rw [facS]; ring
  obtain ⟨a,b⟩ := local_cost acc
  rw [powStep (S n)] at a b
  unfold Approx
  rw [powStep (S n)]
  exact ⟨credit_step (facPos l) ih.1 hx hu hz a,credit_step (facPos l) ih.2 hu hx hz b⟩

theorem approximate {m : Fn M} (dm : Inside m) (z : m 0 = 0) (i : ∀ n, m n < m (S n))
    {x y u v : Real M} (acc : ∀ n, Accuracy m n x y u v) (n : N M) :
    Approx x y u v n (m n) := by
  apply D.ind (r:=fun j => Approx x y u v j (m j)) _ _ _ n
  · obtain ⟨_,rfl⟩ := dm.repr
    unfold Approx Credit
    repeat' first | with_reducible apply dpow | with_reducible apply dplus | with_reducible apply dprod | with_reducible apply dfac | with_reducible apply dnum | fo7
  · unfold Approx
    rw [z,num0,num0,zero_mul,fac0,one_mul]
    exact ⟨credit_zero (llt (zle _) (powGt _)),credit_zero (llt (zle _) (powGt _))⟩
  · exact fun j => approx_step (le_of_lt (i j)) (acc j)

theorem boundEarlier {u v : Real M} {i l K : N M} (h : i ≤ l)
    (b : num u v l ≤ K * fac l) : num u v i ≤ K * fac i := by
  apply (mul_le_mul_iff_left₀ (facPos l)).mp
  have hi := mulMono b (fac i)
  rw [mulDef,mulDef,bandSplit u v h,mul_right_comm K] at hi
  exact ll (leP _ _) hi

theorem shiftBound {a b p q k : N M} (hp : 0 < p)
    (h : a*p ≤ b*q + q*p) (u : b ≤ k*p) : a ≤ S k*q := by
  apply (mul_le_mul_iff_left₀ hp).mp
  apply ll h
  calc
    _ ≤ k*p*q + q*p := monoL _ (mulMono u _)
    _ = _ := by rw [← addOne]; ring

/-- Valid also for the compressed tree, without a separate proof of
preservation or reflection and without standardness of the endpoints. -/
theorem accurate_reduction {m t : Fn M} (h : Tree m t)
    (acc : ∀ n x y, Accuracy m n x y (tableMap t x) (tableMap t y)) :
    Reduces t := by
  intro x y
  have ap (n) := approximate h.1 h.2.2.1 h.2.2.2.1 (fun i => acc i x y) n
  constructor
  · rintro ⟨K,k⟩
    refine ⟨S K,fun n => boundEarlier (h.inc n) ?_⟩
    have b := credit_bound (ap n).2 (llt (zle _) (powGt _))
    rw [mul_comm (fac n) (fac (m n))] at b
    exact shiftBound (facPos _) b (k n)
  rintro ⟨K,k⟩
  refine ⟨S K,fun n => ?_⟩
  have b := credit_bound (ap n).1 (llt (zle _) (powGt _))
  exact shiftBound (facPos _) b (k (m n))

theorem markerReduces {r : Real M} (h : DenseTests r) : Reduces (markerTable r) :=
  accurate_reduction (markerTree r) (markerAccurate h)
end IU823FO.CM642
