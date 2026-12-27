import IU11122MarkedPartition

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

theorem marked_prefix_bound (pr : Probability V.toSets S c η)
    (mg : V.Map g V.omega c)
    (apart : Apart V g) (tot : Totals V h p s)
    (hk : 0 < K) (hm : 0 < M)
    (cost : ∀ n, V.mem n V.omega → ScaledLength K (V.app h (V.app p n)) (V.app η (V.app g n)))
    (mu : V.mem u c) (sub : ∀ n, V.mem n V.omega → V.sub (V.app g n) u)
    (sm : Small V η u (M*K).val) : PrefixCeiling V s (frac 1 M) := by
  obtain ⟨f,pref,read⟩ := measurable_prefixes pr.1 mg
  obtain ⟨_,ms⟩ := tot.1
  obtain ⟨_,mη⟩ := pr.2.1
  let pred := fun n => ∃ x y z, V.atPair s n x ∧ V.atPair f n y ∧ V.atPair η y z ∧
    ∃ a b t l, V.mem a V.omega ∧ V.mem b V.omega ∧ b ≠ V.empty ∧
      NatMul V.toSets b K.val t ∧ (∀ q, V.mem q x ↔ Low V a b q) ∧
      (∀ q, V.mem q l ↔ Low V a t q) ∧ V.sub l z
  have atn (n) (mn : V.mem n V.omega) :
      pred n ↔ ScaledLength K (V.app s n) (V.app η (V.app f n)) := by
    constructor
    · rintro ⟨x,y,z,a,b,t,h⟩
      rw [map_at ms a,map_at pref.1 b,map_at mη t]
      exact scaled_iff.mpr h
    exact fun h => ⟨_,_,_,(ms.2 _ mn).2,(pref.1.2 _ mn).2,(mη.2 _ (pref.1.2 _ mn).1).2,
      scaled_iff.mp h⟩
  have ind := V.induct (push s (push f (push η (V.env K.val)))) (fun z =>
    ∃ x y w, V.atPair (z 1) (z 0) x ∧ V.atPair (z 2) (z 0) y ∧ V.atPair (z 3) y w ∧
      ∃ a b t l, V.mem a V.omega ∧ V.mem b V.omega ∧ b ≠ V.empty ∧
        NatMul V.toSets b (z 4) t ∧ (∀ q, V.mem q x ↔ Low V a b q) ∧
        (∀ q, V.mem q l ↔ Low V a t q) ∧ V.sub l w) (by
          repeat' first | apply dScaledLength | apply D.atPair | apply D.both | apply D.some)
  have alln : ∀ n, V.mem n V.omega → pred n := by
    apply ind
    · apply (atn _ V.laws.infinity.1.1).mpr
      rw [tot.2.1]
      exact scaled_empty hk _
    intro n mn ih
    have sn := V.laws.infinity.1.2 _ mn
    have me := (mg.2 _ mn).1
    have mf := (pref.1.2 _ mn).1
    have cut := pr.2.2.1
    exact (atn _ sn).mpr (scaled_merge hk ((atn _ mn).mp ih) (cost _ mn)
      (tot.2.2 _ sn).1 (cut _ mf) (cut _ me) (cut _ (pref.1.2 _ sn).1)
      (tot.2.2 _ mn).2 (pr.2.2.2.2.2.1 _ _ _ mf me (pref.apart mg apart mn)
        (pref.2.2 _ mn)))
  intro n x mn edge
  rw [← map_at ms edge]
  apply scaled_ceiling hk hm ((atn _ mn).mp (alln _ mn))
  apply small_lower pr (pref.1.2 _ mn).1 mu _ sm
  intro y my
  obtain ⟨i,mi,h⟩ := (read n mn y).mp my
  exact sub i (V.omega_ord.1 _ mn _ mi) y h

end
end IU11122
