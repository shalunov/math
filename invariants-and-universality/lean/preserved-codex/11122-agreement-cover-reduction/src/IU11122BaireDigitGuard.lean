import IU11122GuardedRayExtension

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

/-- The digit lane is tested on all decoded words. -/
def DigitHit (V : ZFCModel.{0}) (π H x n a : V.obj) :=
  ∃ w t, V.atPair H x w ∧ Address V π π V.empty n a t ∧ V.mem t w

def SoleDigit (V : ZFCModel.{0}) (π H x n a : V.obj) :=
  DigitHit V π H x n a ∧ ∀ u, V.mem u V.omega → DigitHit V π H x n u → u = a

def TotalDigit (V : ZFCModel.{0}) (π H x n a : V.obj) :=
  SoleDigit V π H x n a ∨
  (a = V.empty ∧ ¬ ∃ u, V.mem u V.omega ∧ SoleDigit V π H x n u)

theorem dDigitHit (V : ZFCModel.{0}) (π H x n a : Nat) :
    V.D (fun s => DigitHit V (s π) (s H) (s x) (s n) (s a)) := by
  unfold DigitHit Address Slot
  repeat' first | apply D.some | apply D.both | apply D.atPair | apply D.atom |
    apply lifteq | apply tOrdered | apply tIndex | apply tEmpty

theorem dSoleDigit (V : ZFCModel.{0}) (π H x n a : Nat) :
    V.D (fun s => SoleDigit V (s π) (s H) (s x) (s n) (s a)) := by
  unfold SoleDigit
  repeat' first | apply dDigitHit | apply D.both | apply D.every | apply D.imp |
    apply D.equal | apply liftatom | apply tIndex | apply tOmega

theorem dTotalDigit (V : ZFCModel.{0}) (π H x n a : Nat) :
    V.D (fun s => TotalDigit V (s π) (s H) (s x) (s n) (s a)) := by
  unfold TotalDigit
  repeat' first | apply dSoleDigit | apply D.both | apply D.either | apply D.neg |
    apply D.some | apply lifteq | apply liftatom | apply tIndex | apply tOmega | apply tEmpty

theorem digit_hit_iff (sl : Slots V J Q B π ρ) (ch : RealChart V d S α β E H)
    (mx : V.mem x S) (mn : V.mem n V.omega) (ma : V.mem a V.omega) :
    DigitHit V π H x n a ↔ V.mem (addr V π π V.empty n a) (V.app H x) := by
  constructor
  · rintro ⟨w,t,hw,⟨i,⟨_,rfl,h₁⟩,_,rfl,h₂⟩,mt⟩
    unfold addr
    rw [map_at ch.2.1.1 hw,map_at sl.2.2.2.1 h₁,map_at sl.2.2.2.1 h₂]
    exact mt
  exact fun m => ⟨_,_,(ch.2.1.1.2 _ mx).2,digit_addr sl mn ma,m⟩

theorem obs_total_digit (sl : Slots V J Q B π ρ) (ch : RealChart V d S α β E H)
    (mn : V.mem n V.omega) (ma : V.mem a V.omega) :
    Observed V S β (fun x => TotalDigit V π H x n a) := by
  have sig := ch.2.2.2.1.1
  have hit (u) (mu : V.mem u V.omega) : Observed V S β (fun x => DigitHit V π H x n u) :=
    obs_congr (pull_observed ch.2.2.2.2.2 (obs_ray ch.2.2.1 _))
      fun _ mx => (digit_hit_iff sl ch mx mn mu).symm
  have sole (u) (mu : V.mem u V.omega) : Observed V S β (fun x => SoleDigit V π H x n u) := by
    let R : GroundRelation V := fun s v x => DigitHit V (s 0) (s 1) x (s 2) v → v = s 3
    have dr : InternallyCodedRelation V R := fun i v x =>
      (dDigitHit V (i 0) (i 1) x (i 2) v).imp (D.equal V v (i 3))
    refine obs_and sig (hit u mu) (obs_all sig (enumerate_nat V) dr
      (push π (push H (push n (V.env u)))) ?_)
    intro v mv
    exact obs_congr (obs_or sig (obs_not sig (hit v mv)) (obs_const sig (v = u)))
      (fun _ _ => imp_iff_not_or.symm)
  let R : GroundRelation V := fun s v x => SoleDigit V (s 0) (s 1) x (s 2) v
  have dr : InternallyCodedRelation V R := fun i v x => dSoleDigit V (i 0) (i 1) x (i 2) v
  exact obs_or sig (sole a ma) (obs_and sig (obs_const sig (a = V.empty))
    (obs_not sig (obs_some sig (enumerate_nat V) dr (push π (push H (V.env n))) sole)))

theorem total_digit_unique (ma : V.mem a V.omega) (mu : V.mem u V.omega)
    (da : TotalDigit V π H x n a) (du : TotalDigit V π H x n u) : a = u := by
  rcases da with h|⟨rfl,no⟩
  · exact (du.resolve_right (fun k => k.2 ⟨_,ma,h⟩)).2 _ ma h.1
  exact (du.resolve_left (fun k => no ⟨_,mu,k⟩)).1.symm

end
end IU11122
