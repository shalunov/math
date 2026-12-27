import IU11122PairInverse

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

/-- Coordinate and signed-ray tests for an arbitrary parametrized pair. -/
def CoordinateTests (V : ZFCModel.{0}) (X b : V.obj) (e l : V.obj → V.obj) :=
  (∀ n a, V.mem n V.omega → V.mem a V.omega →
    Observed V X b (fun x => V.atPair (e x) n a)) ∧
  ∀ n q, V.mem n V.omega → SignedQ V q →
    Observed V X b (fun x => V.mem q (V.app (l x) n))

variable {code rows : V.obj → V.obj}

theorem bit_tests (sl : Slots V J Q B π ρ) (sig : Sigma V.toSets X b)
    (inputs : ∀ x, V.mem x X → ChartInput V S π ρ (V.app W x) (code x) (rows x))
    (coords : CoordinateTests V X b code rows) (t : V.obj) :
    Observed V X b (fun x => V.mem t (V.app W x)) := by
  by_cases dc : ∃ n a, Address V π π V.empty n a t
  · obtain ⟨n,a,h⟩ := dc
    obtain ⟨mn,ma⟩ := address_bound sl.1 sl.2.2.2.1 h
    exact obs_congr (coords.1 n a mn ma)
      fun x mx => (unpack_digit sl (inputs x mx).2.2 h).symm
  by_cases lc : ∃ n q, Address V π ρ V.one n q t
  · obtain ⟨n,q,h⟩ := lc
    obtain ⟨mn,mq⟩ := address_bound sl.2.2.1 sl.2.2.2.2.2.1 h
    exact obs_congr (coords.2 n q mn ((sl.2.1 _).mp mq)) fun x mx =>
      (unpack_symbol sl (inputs x mx).2.2 (inputs x mx).2.1 h).symm
  refine obs_congr (obs_const sig False) fun x mx => iff_of_false id ?_
  intro m
  rcases ((inputs x mx).2.2 t).mp m with ⟨n,a,h,_⟩|⟨n,q,_,h,_⟩
  · exact dc ⟨n,a,h⟩
  exact lc ⟨n,q,h⟩

theorem coordinate_tests (sl : Slots V J Q B π ρ)
    (inputs : ∀ x, V.mem x X → ChartInput V S π ρ (V.app W x) (code x) (rows x))
    (bits : ∀ t, Observed V X b (fun x => V.mem t (V.app W x))) :
    CoordinateTests V X b code rows := by
  constructor
  · intro n a mn ma
    exact obs_congr (bits _) fun x mx => unpack_digit sl (inputs x mx).2.2 (digit_addr sl mn ma)
  intro n q mn mq
  exact obs_congr (bits _) fun x mx =>
    unpack_symbol sl (inputs x mx).2.2 (inputs x mx).2.1 (letter_addr sl mn mq)

theorem pair_meas_iff (sl : Slots V J Q B π ρ) (sig : Sigma V.toSets X b)
    (rc : Rays V (V.power V.omega) c) (mw : V.Map W X (V.power V.omega))
    (inputs : ∀ x, V.mem x X → ChartInput V S π ρ (V.app W x) (code x) (rows x)) :
    Meas V.toSets X b (V.power V.omega) c W ↔ CoordinateTests V X b code rows :=
  ⟨fun m => coordinate_tests sl inputs (fun t => pull_observed m (obs_ray rc t)),
    fun h => ray_meas sig rc mw (bit_tests sl sig inputs h)⟩

theorem signed_pair_meas_iff (sl : Slots V J Q B π ρ) (sig : Sigma V.toSets X b)
    (ch : RealChart V d S α β E H) (mw : V.Map W X (V.power V.omega))
    (inputs : ∀ x, V.mem x X → ChartInput V S π ρ (V.app W x) (code x) (rows x))
    (mt : V.Map T X S) (eq : ∀ x, V.mem x X → V.app T x = V.app E (V.app W x)) :
    Meas V.toSets X b S β T ↔ CoordinateTests V X b code rows := by
  obtain ⟨_,inv,ra,rb,mE,mH⟩ := ch
  constructor
  · intro m
    refine coordinate_tests sl inputs ?_
    intro t
    refine obs_congr (pull_observed m (pull_observed mH (obs_ray ra t))) ?_
    intro x mx
    rw [eq x mx,inv.2.1 _ ((V.laws.power_spec _ _).mp (mw.2 _ mx).1)]
  intro coords
  have meas := (pair_meas_iff sl sig ra mw inputs).mpr coords
  apply ray_meas sig rb mt
  intro q
  exact obs_congr (pull_observed meas (pull_observed mE (obs_ray rb q)))
    fun x mx => by rw [eq x mx]

theorem reader_coordinates (sl : Slots V J Q B π ρ)
    (rd : PairReader V S π ρ Y F H) (rb : Rays V Y b) :
    CoordinateTests V Y b (V.app F) (V.app H) := by
  constructor
  · intro n a mn ma
    exact obs_congr (obs_ray rb _) fun x mx =>
      unpack_digit sl (rd.2.2.2 x mx).2.2 (digit_addr sl mn ma)
  intro n q mn mq
  exact obs_congr (obs_ray rb _) fun x mx =>
    unpack_symbol sl (rd.2.2.2 x mx).2.2 (rd.2.2.2 x mx).2.1 (letter_addr sl mn mq)

end
end IU11122
