import IU11122SignedRange

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

variable {N O Λ Δ Γ Ξ Φ Ψ Θ : V.obj}

/-- A cylinder and a signed ray each have a Borel representative on
the entire real line, correct at every real decoding to a typed pair. -/
def RealCoordinates (V : ZFCModel.{0}) (S β H Y F M : V.obj) :=
  (∀ n a, V.mem n V.omega → V.mem a V.omega → ∃ D, V.mem D β ∧
    ∀ x, V.mem x S → V.mem (V.app H x) Y →
      (V.mem x D ↔ V.atPair (V.app F (V.app H x)) n a)) ∧
  ∀ n q, V.mem n V.omega → SignedQ V q → ∃ D, V.mem D β ∧
    ∀ x, V.mem x S → V.mem (V.app H x) Y →
      (V.mem x D ↔ V.mem q (V.app (V.app M (V.app H x)) n))

theorem real_coordinates (sl : Slots V J Q B π ρ) (ch : RealChart V d S α β E H)
    (rd : PairReader V S π ρ Y F M) :
    RealCoordinates V S β H Y F M := by
  have obs (t) := pull_observed ch.2.2.2.2.2 (obs_ray ch.2.2.1 t)
  constructor
  · intro n a mn ma
    obtain ⟨D,m,e⟩ := obs (addr V π π V.empty n a)
    exact ⟨D,m,fun x mx my =>
      (e x mx).trans (unpack_digit sl (rd.2.2.2 _ my).2.2 (digit_addr sl mn ma))⟩
  intro n q mn sq
  obtain ⟨D,m,e⟩ := obs (addr V π ρ V.one n q)
  exact ⟨D,m,fun x mx my => (e x mx).trans
    (unpack_symbol sl (rd.2.2.2 _ my).2.2 (rd.2.2.2 _ my).2.1 (letter_addr sl mn sq))⟩

def CodeFor (V : ZFCModel.{0}) (E H Y F M e l x : V.obj) :=
  (∃ a, V.mem a (V.power V.omega) ∧ V.app E a = x) ∧ V.mem (V.app H x) Y ∧
    V.app F (V.app H x) = e ∧ V.app M (V.app H x) = l

theorem one_real_per_pair (sl : Slots V J Q B π ρ) (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (ch : RealChart V d S α β E H) (rd : PairReader V S π ρ Y F M)
    (me : V.Map e V.omega V.omega) (ml : V.Map l V.omega S) :
    ∃! x, CodeFor V E H Y F M e l x := by
  obtain ⟨a,sa,pa⟩ := pair_total sl e l
  have ma := (V.laws.power_spec _ _).mpr sa
  refine ⟨V.app E a,⟨⟨_,ma,rfl⟩,?_⟩,?_⟩
  · rw [ch.2.1.2.1 a sa]
    exact pair_recover sl hs rd ⟨me,ml,pa⟩
  rintro _ ⟨⟨b,mb,rfl⟩,rest⟩
  rw [ch.2.1.2.1 b ((V.laws.power_spec _ _).mp mb)] at rest
  have p := (rd.2.2.2 b rest.1).2.2
  rw [rest.2.1,rest.2.2] at p
  exact congrArg (V.app E) (paired_single p pa)

structure RealDecoder (V : ZFCModel.{0}) (S π ρ d α β E H Y F M : V.obj) : Prop where
  chart : RealChart V d S α β E H
  pairs : PairReader V S π ρ Y F M
  closed : ∀ x, V.mem x S → (SignedAdherent V (V.power V.omega) E x ↔
    ∃ a, V.mem a (V.power V.omega) ∧ V.app E a = x)
  coordinates : RealCoordinates V S β H Y F M
  unique : ∀ e l, V.Map e V.omega V.omega → V.Map l V.omega S →
    ∃! x, CodeFor V E H Y F M e l x

theorem real_decoder (sl : Slots V J Q B π ρ) (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (ch : RealChart V d S α β E H) :
    ∃ Y F M, RealDecoder V S π ρ d α β E H Y F M := by
  obtain ⟨Y,F,M,rd⟩ := pair_reader sl S
  exact ⟨Y,F,M,ch,rd,fun _ mx => signed_range_closed ch.1 (cantor_closed V) mx,
    real_coordinates sl ch rd,fun _ _ me ml => one_real_per_pair sl hs ch rd me ml⟩

end
end IU11122
