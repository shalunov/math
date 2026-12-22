module
public import CornerExpansion14
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo.Corner14
variable {r d : ℕ} {P : ℕ → ℕ → ℝ → ℝ → ℝ}

/-- Genuine joint differentiability with the specified two partials;
    mere existence of partial derivatives is not used as a chain rule. -/
def Joint (r : ℕ) (P : ℕ → ℕ → ℝ → ℝ → ℝ) := ∀ i < r, ∀ j < r,
  ∀ x ∈ Ioo (0:ℝ) 2, ∀ y ∈ Ioo (0:ℝ) 2,
  HasFDerivAt (fun w : ℝ × ℝ => P i j w.1 w.2)
    ((P (i+1) j x y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
     (P i (j+1) x y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x,y)

def atom (d : ℕ) (P : ℕ → ℕ → ℝ → ℝ → ℝ) (s t : Leaf) (u : Space 2) : ℝ :=
  (s.count : ℝ) * (t.count : ℝ) * P s.idx t.idx (u 0 ^ d) (u 1 ^ d) * u 0 ^ s.pow * u 1 ^ t.pow

def expansion (d : ℕ) (P : ℕ → ℕ → ℝ → ℝ → ℝ) (a : Index 2) (u : Space 2) : ℝ :=
  total (leaves d (a 0)) (fun s => total (leaves d (a 1)) (fun t => atom d P s t u))

theorem leaf_index {k : ℕ} {s : Leaf} (h : s ∈ leaves d k) : s.idx ≤ k := by
  induction k generalizing s with
  | zero => simp only [leaves,List.mem_singleton] at h; subst s; exact le_rfl
  | succ k ih =>
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    have H := ih hb
    simp only [step,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> simp only <;> omega

private theorem atom_deriv (hp : Joint r P) (hd : 0 < d) (s t : Leaf) (hs : s.idx < r)
    (hf : t.idx < r) {x y : Space 2} (hx : cube x) (hy : cube y) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun τ => atom d P s t (mix x y τ))
      ((y 0-x 0)*total (step d s) (fun a => atom d P a t (mix x y z)) +
       (y 1-x 1)*total (step d t) (fun b => atom d P s b (mix x y z))) z := by
  let w := mix x y z
  have dw (i : Fin 2) : HasDerivAt (fun τ => mix x y τ i) (y i-x i) z := by
    simpa only [mix,one_mul] using (((hasDerivAt_id' z).mul_const (y i-x i)).const_add (x i))
  have hw (i : Fin 2) : w i ^ d ∈ Ioo (0:ℝ) 2 :=
    ⟨pow_pos ((segment hx hy hz) i).1 _, (pow_lt_one₀ ((segment hx hy hz) i).1.le
      ((segment hx hy hz) i).2 hd.ne').trans (by norm_num)⟩
  have dp (i : Fin 2) (k : ℕ) := (hasDerivAt_pow k (w i)).comp z (dw i)
  let F : ℝ → ℝ × ℝ := fun τ => (mix x y τ 0 ^ d,mix x y τ 1 ^ d)
  have hF : HasDerivAt F (((d:ℝ)*w 0^(d-1)*(y 0-x 0)),((d:ℝ)*w 1^(d-1)*(y 1-x 1))) z :=
    HasDerivAt.prodMk (dp 0 d) (dp 1 d)
  have pp := (hp s.idx hs t.idx hf _ (hw 0) _ (hw 1)).comp_hasDerivAt (f := F) z hF
  have H := (((pp.const_mul ((s.count:ℝ)*t.count)).mul (dp 0 s.pow)).mul (dp 1 t.pow))
  simp only [Function.comp_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',smul_eq_mul,Pi.mul_apply] at H
  convert H using 1
  · rfl
  simp [atom,step,total,pow_add,w]
  ring

private theorem axis_exchange {I J : Type} (xs : List I) (ys : List J)
    (f : I → J → ℝ) (s : I → List I) :
    total (xs.flatMap s) (fun a => total ys (f a)) =
    total xs (fun i => total ys (fun j => total (s i) (fun k => f k j))) := by
  rw [total_flat]
  exact total_congr xs fun i _ => total_swap (s i) ys f

theorem expansion_coherent (hp : Joint r P) (hd : 0 < d) :
    Coherent r (expansion d P) := by
  intro a ha x y hx hy z hz
  let E := fun s t => atom d P s t (mix x y z)
  let A := fun s t => total (step d s) (fun q => E q t)
  let C := fun s t => total (step d t) (fun q => E s q)
  let X := leaves d (a 0)
  let Y := leaves d (a 1)
  have H := total_deriv X (fun s τ => total Y (fun t => atom d P s t (mix x y τ)))
    (fun s => total Y (fun t => (y 0-x 0)*A s t+(y 1-x 1)*C s t)) (fun s hs =>
      total_deriv Y _ _ fun t ht => atom_deriv hp hd s t
        ((leaf_index hs).trans_lt (ha 0)) ((leaf_index ht).trans_lt (ha 1)) hx hy hz)
  convert H using 1
  · rfl
  simp [Fin.sum_univ_two,bump,expansion,leaves,total_add,total_mul]
  change (y 0-x 0) * total (X.flatMap (step d)) (fun s => total Y (E s)) +
    (y 1-x 1) * total X (fun s => total (Y.flatMap (step d)) (E s)) = _
  rw [axis_exchange]
  simp only [total_flat,A,C]

end EAC.ResultI.Count.HP.Geo.Corner14
end
