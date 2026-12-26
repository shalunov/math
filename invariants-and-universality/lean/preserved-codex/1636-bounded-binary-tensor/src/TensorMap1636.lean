import TensorBorel1636

/-! Correctness of the chart formula for the actual tensor operation. -/
noncomputable section
namespace IU.Model1636.Hosts.Binary.Chart
open Steps IU1632 IU1633 RealCount IU1645 TG
open scoped Classical
variable {A I M : Type} [CompleteBooleanAlgebra A] {p q : A}
  {r : V → RealName A} (F : Operation A (Fin 2)) (hr : Bijection r)
  {s t : Sheet} {x : Page A s} {y : Page A t} {z w : Point A}

theorem mask_sum [Fintype I] (p : A) (f : I → Y A) :
    mask p (∑ i, f i) = ∑ i, mask p (f i) := by
  let m : Y A →+ Y A := ⟨⟨mask p,mask_zero p⟩,mask_add p⟩
  exact map_sum m _ _

theorem chart_formula [Fintype I] [Fintype M] {x : Page A I} {y : Page A M}
    {a : I → J} {b : M → J} (hx : Trace r p x a) (hy : Trace r p y b) :
    mask p (form F r (vec a) (vec b)) = mask p (tensor F x y) := by
  rw [vec,vec,map_sum (form F r),LinearMap.sum_apply,tensor,mask_sum,mask_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum,mask_sum,mask_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [form_single,masked]
  exact F.congr p _ _ (by
    intro d n
    fin_cases d
    · exact (hx i 1 n).symm
    exact (hy j 1 n).symm)

theorem tensor_read (hx : Represents r p x z) (hy : Represents r p y w) :
    Agree p (bits (readY r (app F hr z w))) (bits (tensor F x y)) := by
  apply below.mp
  refine trace_cases hr x fun b bp a ha => trace_cases hr y fun c cb d hd => ?_
  have cp := cb.trans bp
  have e := app_at F hr (hx.2 _ bp a ha |>.mono cb) (hy.2 _ cp d hd)
  have g := (matchY hr _ _ _).mp e
  rw [read_write] at g
  exact below.mpr ((masked _ _ _).mp (g.trans (chart_formula F (ha.down cb) hd)))

theorem inverse_read (z : Point A) : (out hr).inv z = z := rfl

theorem out_real (x : RealName A) :
    bits (readY r (writeY hr (asY x))) = x := congrArg bits (read_write hr _)

theorem out_point (z : Point A) : writeY hr (readY r z) = z := by
  apply (IU1631.agree_eq_top_iff _ _).mp
  apply top_unique
  rw [matchY hr,read_write]

end IU.Model1636.Hosts.Binary.Chart
