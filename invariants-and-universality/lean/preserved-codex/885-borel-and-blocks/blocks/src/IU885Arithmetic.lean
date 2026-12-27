import IU885Chart
import IU845Arith

/-! Agreement of finite-cardinal and recursive ordinal arithmetic by
first-order induction. The pair of numerator and denominator is unchanged. -/
namespace InvariantsUniversality.Internal884.Q885.Transfer
open ZF InvariantsUniversality.Internal884.Bind IU822Internal.DiagProb
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {x y z t a b c d v p : M}
set_option maxRecDepth 9000
set_option maxHeartbeats 5000000

theorem add_agree (hx : x ∈ₘ ωₘ) (hy : y ∈ₘ ωₘ) :
    IU845.Add ωₘ x y z ↔ IU822Internal.add x y z := by
  have Z := IU851.Join.host (model M)
  have w := IU851.Join.sameOmega (model M)
  have h : ∃ q, IU845.Add ωₘ x y q ∧ IU822Internal.add x y q := by
    refine omega_induction (fun j => ∃ q, IU845.Add ωₘ x j q ∧ IU822Internal.add x j q)
      (by iu884_formula) ⟨x,Z.addEmpty hx zero,IU822Internal.zf_add_zero (zf822 M)
        (nat822.mpr hx) zero⟩ ?_ y hy
    rintro j _ ⟨q,u,v⟩
    exact ⟨succ q,u.up Z w (mem_succ _) (mem_succ _),
      IU822Internal.zf_add_succ (zf822 M) v (mem_succ _) (mem_succ _)⟩
  obtain ⟨q,u,v⟩ := h
  exact ⟨fun a => u.unique Z w a ▸ v,fun a => IU822Internal.zf_add_unique (zf822 M) v a ▸ u⟩

theorem mul_agree (hx : x ∈ₘ ωₘ) (hy : y ∈ₘ ωₘ) :
    IU845.Mul ωₘ x y z ↔ IU822Internal.mul x y z := by
  have Z := IU851.Join.host (model M)
  have w := IU851.Join.sameOmega (model M)
  have h : ∃ q, IU845.Mul ωₘ x y q ∧ IU822Internal.mul x y q := by
    refine omega_induction (fun j => ∃ q, IU845.Mul ωₘ x j q ∧ IU822Internal.mul x j q)
      (by iu884_formula) ⟨∅ₘ,Z.mulEmpty x zero_nat zero,IU822Internal.zf_mul_zero (zf822 M)
        (nat822.mpr hx) zero⟩ ?_ y hy
    rintro j _ ⟨q,u,v⟩
    obtain ⟨r,k⟩ := IU822Internal.zf_add (zf822 M) v.nat.2.2 (nat822.mpr hx)
    exact ⟨r,u.up Z (mem_succ _) ((add_agree u.1 hx).mpr k),
      IU822Internal.zf_mul_succ (zf822 M) v (mem_succ _) k⟩
  obtain ⟨q,u,v⟩ := h
  exact ⟨fun a => u.unique Z w a ▸ v,fun a => IU822Internal.zf_mul_unique (zf822 M) v a ▸ u⟩

theorem ratio_agree (u : fraction a b) (v : fraction c d) :
    IU845.Smaller ωₘ a b c d ↔ ratioLT a b c d := by
  unfold IU845.Smaller ratioLT
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr (mul_agree (nat822.mp u.1) (nat822.mp v.2.1))
      (and_congr (mul_agree (nat822.mp v.1) (nat822.mp u.2.1)) Iff.rfl)
end InvariantsUniversality.Internal884.Q885.Transfer
