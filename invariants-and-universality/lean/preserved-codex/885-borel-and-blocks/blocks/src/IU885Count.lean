import IU885Budget

/-! Compare the receiver's cardinal injections with exact rational bounds. -/
namespace InvariantsUniversality.Internal884.Q885.Transfer
open ZF InvariantsUniversality.Internal884.Bind IU822Internal.DiagProb IU822Internal.Fair
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {c f μ n D A v X : M}
attribute [local instance] IU845.Join.same
abbrev Amount (M : Type u) [lang.Structure M] [ZF M] := Num (zf822 M)
noncomputable def count (a : Amount M) : IU844.Num (arithmetic M) := ⟨a.val,nat822.mp a.ok⟩

theorem count_mul (a b : Amount M) : count (a*b) = count a * count b := by
  symm
  apply IU844.Num.mul_eq
  exact (IU845.Join.mul (IU851.Join.host (model M)) (w:=ωₘ) (n:=(a*b).val)
    (nat822.mp (a*b).ok)).mp ((mul_agree (nat822.mp a.ok) (nat822.mp b.ok)).mpr (a.muls b))

theorem count_one (M : Type u) [lang.Structure M] [ZF M] : (1 : Amount M).val = num 1 := by
  have z : (0 : Amount M).val = ∅ₘ :=
    IU822Internal.zf_zero_unique (zf822 M) (Num.is_zero (zf822 M)) zero
  exact (succ_eq (0 : Amount M).is_next).trans (congrArg succ z)

theorem cost_ratio {k d i : Amount M} (hk : 0 < k) (hd : 0 < d)
    (s : IU845.Equinum D i.val) (t : IU845.Equinum (power n) d.val)
    (j : WeightLE n D (num 1) k.val) :
    (⟨i,d,hd⟩ : Price M) ≤ ⟨1,k,hk⟩ := by
  have di : IU844.Size D (count i) := (size_iff (nat822.mp i.ok)).mp s
  have dd : IU844.Size (power n) (count d) := (size_iff (nat822.mp d.ok)).mp t
  have h1 : IU844.Size (num 1) (count (1 : Amount M)) := by
    rw [←count_one M]
    exact IU844.Size.self _
  have l : IU844.Size (prod k.val D) (count (k*i)) := by
    rw [count_mul]
    exact (IU844.Size.self (count k)).product di (prod_spec _ _)
  have r : IU844.Size (prod (num 1) (power n)) (count (1*d)) := by
    rw [count_mul]
    exact h1.product dd (prod_spec _ _)
  obtain ⟨F,h,b⟩ := j
  have sub := l.le r ⟨F,IU845.Join.maps.mp (graph845 h),b⟩
  change i*k ≤ 1*d
  rw [mul_comm i]
  exact le_of_not_gt (fun u => mem_irrefl _ (sub _ u))

theorem sizes (m : n ∈ₘ ωₘ) (s : Sub D (power n)) :
    ∃ d i : Amount M, 0 < d ∧ twoPower n d.val ∧ IU845.Equinum D i.val := by
  obtain ⟨d,e⟩ := twoPower_exists (zf822 M) (nat822.mpr m)
  let q : Amount M := ⟨d,e.2.1⟩
  have p := power_count e
  have h : IU844.Size (power n) (count q) := (size_iff (nat822.mp q.ok)).mp p
  obtain ⟨i,v⟩ := h.subset (Y:=D) s
  refine ⟨q,⟨i.val,nat822.mpr i.mem⟩,Num.pos ?_,e,(size_iff (show i.val ∈ₘ ωₘ from i.mem)).mpr v⟩
  intro z
  obtain ⟨_,f,_⟩ := p
  obtain ⟨_,w⟩ := (map845 f).2.1 ∅ₘ (power_spec.mpr (empty_sub _))
  exact z _ ((map845 f).val w).2

theorem Law.clopen_cost (h : Law c f μ) (ad : AD M) (m : n ∈ₘ ωₘ)
    (s : Sub D (power n)) (b : Band n D A) (x : Image f A X)
    {q : Price M} (u : wt X q) {k : Amount M} (hk : 0 < k)
    (e : WeightLE n D (num 1) k.val) : q ≤ ⟨1,k,hk⟩ := by
  obtain ⟨d,i,hd,t,p⟩ := sizes m s
  let a : Price M := ⟨i,d,hd⟩
  apply le_trans (b:=a) _ (cost_ratio hk hd p (power_count t) e)
  obtain ⟨v,r,_⟩ := h.graph.2 A (b.borel m)
  have y := (h.entry (b.borel m) x).mp r
  apply Q.not_lt.mp
  intro l
  have z := (price_read y a).mpr (((finite_content (zf822 M)).wt_below u a).mpr l)
  exact h.band_bound ad m hd t (nat822.mp i.ok) D A v p s b r (edge_iff.mpr z)
end InvariantsUniversality.Internal884.Q885.Transfer
