import IU11122BaireDigitGuard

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

def BaireRule (V : ZFCModel.{0}) (π H x e : V.obj) :=
  ∀ n, V.mem n V.omega → ∃ a, V.atPair e n a ∧ TotalDigit V π H x n a

theorem dBaireRule (V : ZFCModel.{0}) (π H x e : Nat) :
    V.D (fun s => BaireRule V (s π) (s H) (s x) (s e)) := by
  unfold BaireRule
  repeat' first | apply dTotalDigit | apply D.every | apply D.imp | apply D.some |
    apply D.both | apply D.atPair | apply liftatom | apply tIndex | apply tOmega

theorem baire_rule_exists (V : ZFCModel.{0}) (π H x : V.obj) :
    ∃ e, V.Map e V.omega V.omega ∧ BaireRule V π H x e := by
  obtain ⟨R,h⟩ := V.relate V.omega V.omega (push π (push H (V.env x)))
    (fun s => TotalDigit V (s 2) (s 3) (s 4) (s 0) (s 1)) (dTotalDigit V 5 6 7 0 1)
  change V.Rel V.omega V.omega R (TotalDigit V π H x) at h
  obtain ⟨e,me,val⟩ := select h (by
    intro n _
    by_cases yes : ∃ a, V.mem a V.omega ∧ SoleDigit V π H x n a
    · obtain ⟨a,ma,ha⟩ := yes
      exact ⟨a,ma,.inl ha⟩
    exact ⟨_,V.laws.infinity.1.1,.inr ⟨rfl,yes⟩⟩)
  exact ⟨e,me,fun n mn => ⟨_,(me.2 n mn).2,val n mn⟩⟩

structure BaireCodes (V : ZFCModel.{0}) (S β π H Y F K C : V.obj) : Prop where
  graph : V.Map C S K
  map : ∀ x, V.mem x S → V.Map (V.app C x) V.omega V.omega
  digit : ∀ x, V.mem x S → ∀ n, V.mem n V.omega → ∀ a, V.mem a V.omega →
    (V.atPair (V.app C x) n a ↔ TotalDigit V π H x n a)
  obs : ∀ n a, V.mem n V.omega → V.mem a V.omega →
    Observed V S β (fun x => V.atPair (V.app C x) n a)
  typed : ∀ x, V.mem x S → V.mem (V.app H x) Y → V.app C x = V.app F (V.app H x)

theorem total_baire_codes (sl : Slots V J Q B π ρ) (ch : RealChart V d S α β E H)
    (rd : PairReader V S π ρ Y F M) : ∃ K C, BaireCodes V S β π H Y F K C := by
  obtain ⟨K,hk⟩ := V.map_space V.omega V.omega
  obtain ⟨R,h⟩ := V.relate S K (push π (V.env H))
    (fun s => BaireRule V (s 2) (s 3) (s 0) (s 1)) (dBaireRule V 5 6 0 1)
  change V.Rel S K R (BaireRule V π H) at h
  obtain ⟨C,mc,val⟩ := select h (by
    intro x _
    obtain ⟨e,me,rule⟩ := baire_rule_exists V π H x
    exact ⟨e,(hk _).mpr me,rule⟩)
  have map (x) (mx : V.mem x S) := (hk _).mp (mc.2 _ mx).1
  have digit (x) (mx : V.mem x S) (n) (mn : V.mem n V.omega) (a) (ma : V.mem a V.omega) :
      V.atPair (V.app C x) n a ↔ TotalDigit V π H x n a := by
    obtain ⟨u,edge,read⟩ := val x mx n mn
    have mu := (map x mx).2 n mn
    rw [map_at (map x mx) edge] at mu
    constructor
    · intro na
      rw [← map_at (map x mx) na,map_at (map x mx) edge]
      exact read
    intro good
    rw [total_digit_unique ma mu.1 good read]
    exact edge
  refine ⟨K,C,mc,map,digit,fun n a mn ma => obs_congr (obs_total_digit sl ch mn ma)
    (fun x mx => (digit x mx n mn a ma).symm),?_⟩
  intro x mx typed
  obtain ⟨me,_,pa⟩ := rd.2.2.2 _ typed
  apply V.map_ext (map x mx) me
  intro n mn
  obtain ⟨ma,edge⟩ := me.2 n mn
  apply map_at (map x mx)
  apply (digit x mx n mn _ ma).mpr
  left
  have test (a) (ha : V.mem a V.omega) := (digit_hit_iff sl ch mx mn ha).trans
    (unpack_digit sl pa (digit_addr sl mn ha))
  exact ⟨(test _ ma).mpr edge,fun v mv hv => (map_at me ((test _ mv).mp hv)).symm⟩

end
end IU11122
