module
public import HornDerivative14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo.Corner14.Horn
variable {r d : ℕ} {P : ℕ → ℕ → ℝ → ℝ → ℝ}

theorem entry_coherent (h : smoothWedge (2*r) P) (hd : 0 < d) :
    Coherent r (fun a => entry d P (a 0) (a 1)) := by
  intro a ha x y hx hy t ht
  let k := a 0
  let l := a 1
  let u := fun s => mix x y s 0
  let v := fun s => mix x y s 1
  let Ux := y 0 - x 0
  let Vy := y 1 - x 1
  let A := Ux/u t
  let C := Vy/v t
  let f := fun s => u s ^ d
  let g := fun s => horn d (u s) (v s)
  have hu : u t ∈ Ioo (0:ℝ) 1 := (segment hx hy ht) 0
  have hv : v t ∈ Ioo (0:ℝ) 1 := (segment hx hy ht) 1
  have hu' : HasDerivAt u Ux t := by
    simpa only [u,Ux,mix,one_mul] using (((hasDerivAt_id' t).mul_const (y 0-x 0)).const_add (x 0))
  have hv' : HasDerivAt v Vy t := by
    simpa only [v,Vy,mix,one_mul] using (((hasDerivAt_id' t).mul_const (y 1-x 1)).const_add (x 1))
  have du (j : ℕ) : HasDerivAt (fun s => u s^j) ((j:ℝ)*u t^j*A) t := logpow hu' hu.1.ne' j
  have dv (j : ℕ) : HasDerivAt (fun s => v s^j) ((j:ℝ)*v t^j*C) t := logpow hv' hv.1.ne' j
  have hf : HasDerivAt f (f t*d*A) t := by simpa only [f,mul_comm (u t ^ d) (d:ℝ)] using du d
  have hg : HasDerivAt g (g t*d*(A+C)) t := by
    have H := ((du d).mul (dv d)).div_const 2
    convert H using 1
    · rfl
    dsimp [g,horn];ring
  have hf0 : f t ∈ Ioo (0:ℝ) 2 :=
    ⟨pow_pos hu.1 _,(pow_lt_one₀ hu.1.le hu.2 hd.ne').trans (by norm_num)⟩
  have hg0 : g t ∈ Ioo (0:ℝ) (f t) := by
    change 0 < u t ^ d * v t ^ d / 2 ∧ u t ^ d * v t ^ d / 2 < u t ^ d
    constructor
    · exact div_pos (mul_pos hf0.1 (pow_pos hv.1 d)) (by norm_num)
    have hpos : 0 < u t ^ d := hf0.1
    nlinarith [mul_le_of_le_one_right hpos.le (pow_le_one₀ hv.1.le hv.2.le (n := d))]
  have hs (s) (hs : s ∈ allTerms d k l) : s.1 < 2*r ∧ s.2.1 < 2*r := by
    obtain ⟨i,j,_⟩ := support hs
    have hk : k < r := ha 0
    have hl : l < r := ha 1
    omega
  let F := basis P (f t) (g t)
  have H := logeval (d := d) h hs hf hg hf0 hg0
  have H' := H.div ((du k).mul (dv l)) (show (fun τ => u τ^k * v τ^l) t ≠ 0
    from mul_ne_zero (pow_ne_zero _ hu.1.ne') (pow_ne_zero _ hv.1.ne'))
  convert H' using 1
  · rfl
  simp [Fin.sum_univ_two,bump]
  change Ux * entry d P (k+1) l (mix x y t) + Vy * entry d P k (l+1) (mix x y t) =
    ((A*eval _ (U d 0 F)+C*eval _ (V d 0 F))*(u t^k*v t^l)
    - eval (allTerms d k l) F*((k*u t^k*A)*v t^l + u t^k*((l:ℝ)*v t^l*C))) / (u t^k*v t^l)^2
  rw [bumpU,bumpV]
  change Ux * (eval (allTerms d (k+1) l) F/(u t^(k+1)*v t^l)) +
    Vy * (eval (allTerms d k (l+1)) F/(u t^k*v t^(l+1))) = _
  dsimp only [A,C]
  rw [pow_succ,pow_succ]
  field_simp [hu.1.ne',hv.1.ne']
  ring

end EAC.ResultI.Count.HP.Geo.Corner14.Horn
end
