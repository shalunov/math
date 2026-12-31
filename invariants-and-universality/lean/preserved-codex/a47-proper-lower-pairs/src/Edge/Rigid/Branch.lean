import Edge.Rigid.Translate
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

theorem mat_summation (u : Matrix F) (v : Matrix G) (w : Matrix H) (m n q d : N M)
    (e : ∀ i, i < q → ∀ j, j < d → F i j + m*G i j = n*H i j) :
    totalMat q d F + m*totalMat q d G = n*totalMat q d H :=
  summation (u.total d) (v.total d) (w.total d) _ _ _ fun i l =>
    summation (u.row i) (v.row i) (w.row i) _ _ _ (e i l)

theorem cost_total (u : Row n q op) (m : Matrix op) (a : Matrix F) (b : Matrix G)
    (h : Matrix H) (d : N M) :
    expense n q d op (diffRow n F) (diffRow n G) H +
      n*topCost n q d F G H = n*n*nodeCost n q d op F G H := by
  have r : Matrix (fun x t => cost n q op (diffRow n F) (diffRow n G) x (H x t)) :=
    cost_matrix m (diff_matrix a _) (diff_matrix b _) h n q
  have y : Matrix (fun x t => offsetGap q (H x t) (meanSum n F) (meanSum n G)) :=
    fun x t => offsetD (mean_in a _) (mean_in b _) q (h x t)
  have z : Matrix (fun x t => rawGap n q F (move op q x (H x t) G)) := node_matrix m a b h n q
  exact mat_summation r y z n (n*n) n d (fun _ l _ _ => cost_identity u m a b l _)

theorem settle {U V E X Y Z C : N M} (l : 0 < n)
    (a : U + n*V = n*n*E) (b : X + n*Y = n*n*Z) (p : d*(n*U) ≤ C*X) :
    (n*d)*(n*E)+C*Y ≤ C*(n*Z)+(n*d)*V := by
  obtain ⟨r,t⟩ := apart p
  rw [plus_eq] at t
  apply cancel_factor l
  apply ll (leP _ r)
  rw [plus_eq]
  exact .inl (by grind only)

/-- A node of the martingale tree with d remaining label words.
No centering premise is needed on either of the two original arrays. -/
theorem branch (u : Row n q op) (m : Matrix op) (p : Prime q) (a : Matrix F) (b : Matrix G)
    (h : Matrix H) (v : ∀ x, x < n → ∀ t, t < d → H x t < q) :
    (n*d)*(n*raw n q G)+factor q*topCost n q d F G H ≤
      factor q*(n*nodeCost n q d op F G H)+(n*d)*base2 n q G :=
  settle u.pos (diff_energy b n q) (cost_total u m a b h d)
    (conditional u m p (diff_matrix a _) (diff_matrix b _) h v (diff_center b _ _))

theorem concrete_branch {u v : Fn M} {B : Real M}
    (a : Inside u) (b : Inside v) (h : t ≤ 1)
    (z : Directed.ask (triple (letters M).project B u v) n ≠ t)
    (i j k : N M) (l : Matrix F) (r : Matrix G) (s : Matrix H)
    (y : ∀ x, x < (letters M).size k → ∀ w, w < d → H x w < (design M).prime (cp n t)) :
    let N₀ := (letters M).size k
    let q := (design M).prime (cp n t)
    let F' := present u k i F
    let G' := present u k j G
    (N₀*d)*(N₀*raw N₀ q G')+factor q*topCost N₀ q d F' G' H ≤
      factor q*(N₀*nodeCost N₀ q d (entry B u v k) F' G' H)+(N₀*d)*base2 N₀ q G' := by
  have m : Matrix (entry B u v k) := entry_inside B u v k
  have p : Prime ((design M).prime (cp n t)) := by rw [prime_table];exact seq_prime _
  exact branch (actual_row a b h z k) m p (present_in l u k i) (present_in r u k j) s y

end Edge.Rigid
