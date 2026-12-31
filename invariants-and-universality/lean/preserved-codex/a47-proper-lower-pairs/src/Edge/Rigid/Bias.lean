import Edge.Rigid.Deficit
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge.Rigid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w q r x y z : N M} {a b c f o : Fn M}
variable {p p' : Γ → N M}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
open Directed.Product Directed.Product.Letter Directed.Product.PrimeRow
set_option maxHeartbeats 75000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor
variable {T : N M → N M → N M} {u v : Fn M} {B R Z : Real M}
variable {P Q : N M}
variable {U V W : Γ → M.obj} {I₁ I₂ I₃ I₄ I₅ I₆ : Γ → N M}

variable {g h : Fn M}

theorem miss_tri (x y z : N M) : miss x y ≤ miss x z + miss y z := by
  by_cases a : x = y
  · rw [miss,ite_eq_left a]
    exact zle _
  by_cases b : x = z
  · have c : y ≠ z := fun h => a (b.trans h.symm)
    rw [miss,miss,miss,ite_eq_right a,ite_eq_left b,ite_eq_right c]
    exact leQ _ _
  rw [miss,miss,ite_eq_right a,ite_eq_right b]
  exact leP _ _

theorem miss_in (a : Inside f) (z : N M) : Inside (fun i => miss (f i) z) :=
  graph_exists (missD ((FnV.fixed a).call (Num.norm (V.root M))) (Num.const _))

theorem mismatch_pair (a : Inside f) (n z : N M) :
    disagreement n f ≤ 2*(n*mismatchCount n f z) := by
  let p := fun i => miss (f i) z
  have u : Inside p := miss_in a z
  have b := add_in (inside_const (mismatchCount n f z)) (fnProd (inside_const n) u)
  have w : disagreement n f ≤ sigma n (fun i => mismatchCount n f z + n*p i) := by
    apply sigma_mono (disagree_in a n) b
    intro i _
    have s := sigma_mono (miss_in a (f i)) (add_in u (inside_const (p i))) (n:=n)
      (fun j _ => miss_tri (f j) (f i) z)
    rw [sum_add u (inside_const _),sum_const] at s
    exact s
  apply ll w
  rw [sum_add (inside_const _) (fnProd (inside_const _) u),sum_lmul _ u,sum_const]
  exact .inl (by unfold mismatchCount p;grind only)

theorem fixed_miss (a : x < q) (d : y < q) (u : z < q) (e : cyc q x z = t) :
    miss y x ≤ miss (cyc q y z) w + miss w t := by
  by_cases h : y = x
  · rw [miss,ite_eq_left h]
    exact zle _
  by_cases k : w = t
  · have b : cyc q y z ≠ w := fun v =>
      h ((cyc_latin _).cancel d u a u (.inr rfl) (v.trans (k.trans e.symm))).1
    rw [miss,miss,ite_eq_right h,ite_eq_right b];exact leP _ _
  rw [miss,miss,miss,ite_eq_right h,ite_eq_right k];exact leQ _ _

theorem fixed_pair (m : Matrix T) (s : Marginal n T) (a : Inside f) (b : Inside g)
    (c : Inside h) (u : ∀ x, x < n → f x < q) (w : ∀ x, x < n → h x < q)
    (p : y < n) (j : x < q) (e : cyc q x (f y) = z) :
    mismatchCount n h x ≤ sigma n (fun i => errors q T f g h i y) + mismatchCount n g z := by
  have r := col (errors_in m a b c q) y
  have v := miss_in b z
  have d := fnComp v (col m y)
  have t := sigma_mono (miss_in c x) (add_in r d) (n:=n)
    (fun i k => fixed_miss (w:=g (T i y)) j (w i k) (u y p) e)
  rw [sum_add r d,s.reindex m v p] at t
  exact t

def loss (q : N M) := 2*(1+factor q*2)

theorem scalar_bound (m : Matrix T) (s : Marginal n T) (a : Inside f) (b : Inside g)
    (c : Inside h) (u : ∀ x, x < n → f x < q) (v : ∀ x, x < n → g x < q)
    (w : ∀ x, x < n → h x < q) (p : 0 < n)
    (r : Outcome n q (tabulate f) (tabulate g) T h) :
    disagreement n h ≤ loss q * totalMat n n (errors q T f g h) := by
  obtain ⟨z,d,e⟩ := low_average (disagree_in b n) p
  have B := ll e (bias m s a b c u v w p r)
  have K : Matrix (errors q T f g h) := errors_in m a b c q
  have L : Matrix (fun i j => errors q T f g h j i) := fun i j => K j i
  obtain ⟨y,l,t⟩ := low_average (L.total n) p
  rw [interchange L n n] at t
  obtain ⟨x,j,E⟩ := rotate (u _ l) (v _ d)
  rw [cyc_comm] at E
  have A := fixed_pair m s a b c u w l j E
  apply ll (mismatch_pair c n x)
  apply ll (Energy.left_mono 2 (Energy.left_mono n A))
  apply ll _ (ll (Energy.left_mono 2 (sum_mono t B)) _)
  · simp only [mul_eq,plus_eq];exact .inl (by grind only)
  simp only [mul_eq,plus_eq,totalMat,loss]
  exact .inl (by grind only)

end Edge.Rigid
