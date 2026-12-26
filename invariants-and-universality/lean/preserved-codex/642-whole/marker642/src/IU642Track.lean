import IU642Squeeze

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}


/-- Comparison of two nonnegative fractions allowing an additive constant. -/
def LeFrac (a p b q k : N M) := a*q ≤ b*p+k*p*q

theorem LeFrac.join {a p b q c r k l : N M} (h : LeFrac a p b q k)
    (u : LeFrac b q c r l) (e : 0 < q) : LeFrac a p c r (k+l) := by
  unfold LeFrac at *
  apply (mul_le_mul_iff_left₀ e).mp
  calc
    _ = a*q*r := by ring
    _ ≤ (b*p+k*p*q)*r := mulMono h _
    _ = b*r*p+k*p*q*r := by ring
    _ ≤ (c*q+l*q*r)*p+k*p*q*r := monoL _ (mulMono u _)
    _ = _ := by ring

theorem LeFrac.sum {a p b q c d k l : N M} (h : LeFrac a p b q k)
    (u : LeFrac c p d q l) : LeFrac (a+c) p (b+d) q (k+l) := by
  unfold LeFrac at *
  rw [add_mul,add_mul,add_mul,add_mul _ _ q,add_add_add_comm]
  exact add_le_add h u

theorem LeFrac.scale {a p b q k : N M} (h : LeFrac a p b q k) (i : N M) :
    LeFrac (i*a) p (i*b) q (i*k) := by
  unfold LeFrac at *
  simpa only [mul_add,mul_assoc] using mul_le_mul_of_nonneg_left h (zle i)

theorem beforeLeFrac (a b : Real M) {i l : N M} (h : i ≤ l) :
    LeFrac (num a b i) (fac i) (num a b l) (fac l) 0 := by
  unfold LeFrac; rw [bandSplit a b h]; exact ll (leP _ _) (leP _ _)

theorem afterLeFrac (a b : Real M) (n : N M) :
    LeFrac (num a b (S n)) (fac (S n)) (num a b n) (fac n) 1 := by
  unfold LeFrac
  rw [numStep,add_mul,facS,one_mul,mul_right_comm (num a b n),mul_assoc]
  apply monoR
  apply mulMono
  rw [← addOne,mul_add,mul_one]
  unfold delta; split
  · exact zle _
  exact leQ _ _

def Track (m a b : Fn M) := ∃ k j : N M, ∀ n l, m n ≤ l → l ≤ m (S n) →
  LeFrac (a n) (fac n) (b l) (fac l) k ∧ LeFrac (b l) (fac l) (a n) (fac n) j

variable {m t a b c d : Fn M}

theorem trackPair (h : Tree m t) {x y : Real M}
    (acc : ∀ n, Accuracy m n x y (tableMap t x) (tableMap t y)) :
    Track m (num x y) (num (tableMap t x) (tableMap t y)) := by
  have ap (n) := approximate h.1 h.2.2.1 h.2.2.2.1 acc n
  refine ⟨1+0,0+(1+1),fun n l u v => ?_⟩
  have a := credit_bound (ap n).1 (llt (zle _) (powGt _))
  have b := credit_bound (ap (S n)).2 (llt (zle _) (powGt _))
  rw [mul_comm (fac (S n)) (fac (m (S n)))] at b
  constructor
  · apply LeFrac.join _ (beforeLeFrac _ _ u) (facPos _)
    unfold LeFrac; rw [one_mul]; exact a
  apply LeFrac.join (beforeLeFrac _ _ v) _ (facPos _)
  apply LeFrac.join _ (afterLeFrac _ _ n) (facPos _)
  unfold LeFrac; rw [one_mul]; exact b

theorem Track.add (h : Track m a b) (u : Track m c d) :
    Track m (a ⊹ c) (b ⊹ d) := by
  obtain ⟨k,j,g⟩ := h
  obtain ⟨s,r,t'⟩ := u
  exact ⟨k+s,j+r,fun n l x y =>
    ⟨(g n l x y).1.sum (t' n l x y).1,(g n l x y).2.sum (t' n l x y).2⟩⟩

theorem Track.scale (h : Track m a b) (p : N M) : Track m (p ⊙ a) (p ⊙ b) := by
  obtain ⟨k,j,g⟩ := h
  exact ⟨p*k,p*j,fun n l x y => ⟨(g n l x y).1.scale p,(g n l x y).2.scale p⟩⟩

theorem Tree.crossing (h : Tree m t) (l : N M) : ∃ n, m n ≤ l ∧ l ≤ m (S n) := by
  let P := fun n => l < m n
  have z := least_spec (P:=P) ((Num.const l).lt ((FnV.fixed h.1).call (Num.norm (V.root _))))
    ⟨S l,tll (next _) (h.inc _)⟩
  rcases casesN (least P) with u|⟨n,u⟩
  · rw [u] at z
    exact (nlt (zle l) (h.2.2.1 ▸ (show l < m 0 from z.1) : l < 0)).elim
  rw [u] at z
  exact ⟨n,le_of_not_gt (z.2 n (next _)),le_of_lt z.1⟩

theorem Track.send (tree : Tree m t) (u : Track m a b) (v : Track m c d) (h : a ≼ₕ c) :
    b ≼ₕ d := by
  obtain ⟨_,j,g⟩ := u
  obtain ⟨s,_,f⟩ := v
  obtain ⟨k,r⟩ := h
  refine ⟨(j+k)+s,fun l => ?_⟩
  obtain ⟨n,x,y⟩ := tree.crossing l
  have q : LeFrac (a n) (fac n) (c n) (fac n) k := by
    unfold LeFrac; rw [← add_mul]; exact mulMono (r _) _
  have e := ((g n l x y).2.join q (facPos _)).join (f n l x y).1 (facPos _)
  unfold LeFrac at e; rw [← add_mul] at e
  exact (mul_le_mul_iff_left₀ (facPos _)).mp e
end IU823FO.CM642
