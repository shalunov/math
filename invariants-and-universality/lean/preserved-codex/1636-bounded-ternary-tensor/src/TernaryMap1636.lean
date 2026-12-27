import TernaryBorel1636

/-! The signed finite chart formula computes the named tensor on every
Boolean piece. No choice of a global support for a mixed input is used. -/
noncomputable section
namespace IU.Model1636.Hosts.Ternary.Chart
open Steps IU1632 IU1633 RealCount IU1645 TG
open Binary.Chart (Page Sheet Trace trace_cases)
open scoped Classical
variable {A I M : Type} [CompleteBooleanAlgebra A] {p q : A}
  {r : V → RealName A} (F : Operation A (Fin 2)) (hr : Bijection r)
  {s t : Sheet} {x : Page A s} {y : Page A t} {z w : Point A}
  {κ : Coef s} {σ : Coef t}

def maskLinear (p : A) : Y A →ₗ[K] Y A :=
  AddMonoidHom.toZModLinearMap 3 ⟨⟨mask p,mask_zero p⟩,mask_add p⟩
theorem mask_sum [Fintype I] (p : A) (f : I → Y A) :
    mask p (∑ i, f i) = ∑ i, mask p (f i) := map_sum (maskLinear p) _ _
theorem mask_scale (p : A) (k : K) (a : Y A) :
    mask p (k • a) = k • mask p a := map_smul (maskLinear p) k a

theorem chart_formula [Fintype I] [Fintype M] {x : Page A I} {y : Page A M}
    (κ : I → NZ) (σ : M → NZ) {a : I → J} {b : M → J}
    (hx : Trace r p x a) (hy : Trace r p y b) :
    mask p (form F r (vec κ a) (vec σ b)) = mask p (tensor F κ σ x y) := by
  rw [vec,vec,map_sum (form F r),LinearMap.sum_apply,tensor,mask_sum,mask_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum,mask_sum,mask_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [form,Finsupp.linearCombination_single,LinearMap.smul_apply,Finsupp.linearCombination_single,
    mask_scale,mask_scale,mask_scale p (κ i).val,mask_scale p (σ j).val]
  have e := F.congr p (Binary.duo (r (a i).2) (r (b j).2)) (Binary.duo (x i 1) (y j 1)) (by
    intro d n
    fin_cases d
    · exact (hx i 1 n).symm
    exact (hy j 1 n).symm)
  rw [asY_congr e]

theorem tensor_read (hx : Represents r p κ x z) (hy : Represents r p σ y w) :
    Agree p (bits (readY r (app F hr z w))) (bits (tensor F κ σ x y)) := by
  apply below.mp
  refine trace_cases hr x fun b bp a ha => trace_cases hr y fun c cb d hd => ?_
  have cp := cb.trans bp
  have e := app_at F hr (hx.2 _ bp a ha |>.mono cb) (hy.2 _ cp d hd)
  have g := read_eq r e
  rw [read_write] at g
  exact below.mpr ((masked _ _ _).mp (g.trans (chart_formula F κ σ (ha.down cb) hd)))

theorem tensor_real (hx : Represents r p κ x z) (hy : Represents r p σ y w) :
    Agree p (realOfColor r (app F hr z w)) (bits (tensor F κ σ x y)) :=
  agree_trans (below.mp ((valid_point hr _ _).mp (app_mem F hr _ _ _))) (tensor_read F hr hx hy)
end IU.Model1636.Hosts.Ternary.Chart
