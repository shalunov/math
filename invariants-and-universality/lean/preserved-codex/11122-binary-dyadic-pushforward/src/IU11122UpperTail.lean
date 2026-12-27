import IU11122LowerTail

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ : V.obj} {A₀ B₀ C₀ D₀ M₀ N₀ : N V}

theorem upper_mesh {k l : N V} (h : A₀*D₀ < k*B₀)
    (large : D₀*B₀ < M₀) (eq : k*M₀ ≤ (l+1)*D₀) :
    A₀*M₀ < l*B₀ := by
  apply lt_of_not_ge
  intro bad
  have le : l*B₀*D₀ + M₀ ≤ l*B₀*D₀ + D₀*B₀ := calc
    _ ≤ A₀*M₀*D₀ + M₀ := add_le_add_left (mul_le_mul_of_nonneg_right bad (N.nonneg _)) _
    _ = (A₀*D₀+1)*M₀ := by ring
    _ ≤ k*B₀*M₀ := mul_le_mul_of_nonneg_right (step_le.mpr h) (N.nonneg _)
    _ = k*M₀*B₀ := by ring
    _ ≤ (l+1)*D₀*B₀ := mul_le_mul_of_nonneg_right eq (N.nonneg _)
    _ = _ := by ring
  exact (plus_strict large _).not_ge le

theorem high_tail (hd : Dyadic V d) (hf : BinaryRun V u f) (lim : BinaryLimit V d f y)
    (n : N V) (ones : Tail V u n.val true) :
    Principal V (plusQ (digitNum hf n+1) (hd.width n)) y := by
  intro q
  refine ⟨fun m => binary_upper hd hf lim m n,?_⟩
  intro l
  obtain ⟨a,b,pb,rfl|⟨pa,rfl⟩⟩ := (lessQ_iff.mp l).1
  · let m := max n (hd.width n*b)
    have le : n ≤ m := le_max_left _ _
    have large : hd.width n*b < hd.width m := (le_max_right _ _).trans_lt (hd.growth m)
    have eq : (digitNum hf n+1) * hd.width m ≤ (digitNum hf m+1) * hd.width n := by
      refine track_induct hf hd true false n m le ?_
      intro i ni
      have h := (ones _ i.num (fun v => ni.not_gt (N.lt.mpr v))).mpr rfl
      have e := ((digit_step hf i).resolve_right (fun v => v.1 h)).2
      change digitNum hf i+1+(digitNum hf i+1) ≤ digitNum hf (i+1)+1
      rw [e];apply le_of_eq;ring
    exact (binary_spec hd hf lim).mpr ⟨m,(lessQ_pp pb (hd.pos m)).mpr
      (upper_mesh ((lessQ_pp pb (hd.pos n)).mp l) large eq)⟩
  exact (binary_unit hd hf lim).1 _ (lessQ_iff.mpr
    ⟨sign_minus pa pb,sign_plus _ N.one_pos,lt_mp _ _ _ _⟩)

theorem high_canonical (hd : Dyadic V d) (hf : BinaryRun V u f) (lim : BinaryLimit V d f y)
    (n : N V) :
    Principal V (plusQ (digitNum hf n+1) (hd.width n)) y ↔ Tail V u n.val true := by
  refine ⟨?_,high_tail hd hf lim n⟩
  intro h i mi ni
  let m : N V := ⟨i,mi⟩
  have le : n ≤ m := le_of_not_gt fun t => ni (N.lt.mp t)
  apply iff_of_true _ rfl
  by_contra no
  have e := ((digit_step hf m).resolve_left (fun t => no t.1)).2
  have bound := (nested2 hf hd le).2
  have l : (digitNum hf (m+1)+1)*hd.width n < (digitNum hf n+1)*hd.width (m+1) := by
    rw [e,hd.step,mul_add]
    apply lt_of_lt_of_le _ (add_le_add bound bound)
    rw [← add_mul]
    apply times_lt _ (hd.pos n)
    rw [show digitNum hf m+1+(digitNum hf m+1)=digitNum hf m+digitNum hf m+1+1 by ring]
    exact plus_incr _ N.one_pos
  have t := (h _).mpr ((lessQ_pp (hd.pos (m+1)) (hd.pos n)).mpr l)
  exact ((lessQ_pp (hd.pos (m+1)) (hd.pos (m+1))).mp (binary_upper hd hf lim t (m+1))).false

end
end IU11122
