import IU222WavePair
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y F : Real M → Real M}


open IU863.Labels.Walsh Lean.Grind.OrderedRing
set_option maxHeartbeats 12000000
variable {m c h : N M} {A₀ B₀ : Real M → Z M}


def Attenuates (U D B C : Z M) : Prop :=
  0 < C ∧ 0 ≤ B ∧ B ≤ C ∧ U*(C-B) ≤ 2*D*C ∧ D*B ≤ 2*U*(C-B)

theorem attD {U D B C : Γ → Z M} (u : ZV A U) (d : ZV A D) (b : ZV A B) (c : ZV A C) :
    IU823FO.D A (fun t => Attenuates (U t) (D t) (B t) (C t)) := by
  let z := ZV.const (A:=A) (0:Z M)
  let t := ZV.const (A:=A) (2:Z M)
  exact ((c.le z).neg.congr (fun _ => by grind)).and ((z.le b).and ((b.le c).and
    (((u.mul (c.sub b)).le ((t.mul d).mul c)).and ((d.mul b).le ((t.mul u).mul (c.sub b))))))

theorem att_step {U D B C P R H X Y : Z M} (w : Attenuates U D B C)
    (u : 0 ≤ U) (p : 0 ≤ P) (r : 0 < R) (l : P ≤ R) (h : 0 ≤ H)
    (x : 2*X = P*B) (y : 2*Y = R*C)
    (t : U*(R-P) ≤ 2*H*R) (q : H*R ≤ 2*U*(R-P)) :
    Attenuates U (D+H) X Y := by
  obtain ⟨a,b,c,d,e⟩ := w
  have j := mul_pos r a
  have k := mul_nonneg p b
  have m := mul_le_mul_of_nonneg_left c p
  have n := mul_le_mul_of_nonneg_right l (show 0 ≤ C by grind)
  have L := mul_le_mul_of_nonneg_right l b
  have J := mul_le_mul_of_nonneg_left c (show 0 ≤ R-P by grind)
  have W := mul_le_mul_of_nonneg_left l h
  have V := mul_le_mul_of_nonneg_left J u
  have S := mul_le_mul_of_nonneg_left d (show 0 ≤ R by grind)
  have T := mul_le_mul_of_nonneg_left t (show 0 ≤ C by grind)
  have I := mul_le_mul_of_nonneg_left e p
  have K := mul_le_mul_of_nonneg_left q b
  have G := mul_le_mul_of_nonneg_right W b
  have near : U * (R*C - P*B) ≤ 2 * (D+H) * (R*C) := by grind
  have far : (D+H) * (P*B) ≤ 2*U*(R*C-P*B) := by grind
  rw [←x,←y] at near far
  unfold Attenuates
  grind

theorem δ_gap (i j : N M) :
    num (Decode.square (Decode.gap i j)) = δ i j := by
  rw [Decode.square,nweight,δ]
  rcases IU823FO.total i j with l|l
  · obtain ⟨a,rfl⟩ := IU821FO.apart l
    rw [Decode.gap,ite_eq_left (leP _ _),cut_plus,nadd]; grind
  obtain ⟨a,rfl⟩ := IU821FO.apart (.inr l)
  rw [Directions.symmetric_gap,Decode.gap,ite_eq_left (leP _ _),cut_plus,nadd]; grind

end Switch
end IU222FO.Decode
