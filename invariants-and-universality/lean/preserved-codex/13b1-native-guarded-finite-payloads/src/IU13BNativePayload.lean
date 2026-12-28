import InternalMaps16410

namespace IU13B1.RankClock
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {n m κ D A B C K E w v a b j r s : M.obj}

/-- The payload records exact finite prefixes of decoded outputs, a
    numerical certificate and input branch, and two rank lanes. The mode is fixed by
    the signed root and stays unchanged along arcs. -/
def FiniteSigned (M : ZFCModel.{0}) (o κ n mode w : M.obj) :=
  ∃ a b j l r s w₁ w₂ w₃ w₄ w₅, w = M.ordered mode w₁ ∧ w₁ = M.ordered a w₂ ∧
    w₂ = M.ordered b w₃ ∧ w₃ = M.ordered j w₄ ∧ w₄ = M.ordered l w₅ ∧ w₅ = M.ordered r s ∧
    M.sub a n ∧ M.sub b n ∧ M.Map j n o ∧ M.Map l n o ∧ M.Map r n κ ∧ M.Map s n κ

theorem native_finiteSigned_def (M : ZFCModel.{0}) (o κ n mode w : Nat) :
    M.D (fun t => FiniteSigned M (t o) (t κ) (t n) (t mode) (t w)) := by
  unfold FiniteSigned
  sets16410

/-- Concrete coded carrier pairs states of the original physical clock
    with bounded signed payloads. No full strategy or payoff is assumed. -/
def PayloadAt (M : ZFCModel.{0}) (D o κ n mode v : M.obj) :=
  ∃ w q, v = M.ordered q w ∧ M.mem q D ∧ FiniteSigned M o κ n mode w

theorem native_payload_def (M : ZFCModel.{0}) (D o κ n mode v : Nat) :
    M.D (fun t => PayloadAt M (t D) (t o) (t κ) (t n) (t mode) (t v)) := by
  unfold PayloadAt FiniteSigned
  sets16410

theorem native_carrier_at (M : ZFCModel.{0}) (D κ n mode : M.obj) :
    ∃ Z, ∀ v, M.mem v Z ↔ PayloadAt M D M.omega κ n mode v := by
  obtain ⟨N,np⟩ := M.cartesian n M.omega
  obtain ⟨J,jp⟩ := M.cartesian n κ
  obtain ⟨P,p0⟩ := M.cartesian (M.power J) (M.power J)
  obtain ⟨Q,q0⟩ := M.cartesian (M.power N) P
  obtain ⟨Q',q1⟩ := M.cartesian (M.power N) Q
  obtain ⟨R,r0⟩ := M.cartesian (M.power n) Q'
  obtain ⟨S,s0⟩ := M.cartesian (M.power n) R
  obtain ⟨T,t0⟩ := M.cartesian (M.singleton mode) S
  obtain ⟨U,u0⟩ := M.cartesian D T
  obtain ⟨Z,cut⟩ := M.cut U (push D (push M.omega (push κ (push n (M.env mode)))))
    (fun t => PayloadAt M (t 1) (t 2) (t 3) (t 4) (t 5) (t 0)) (native_payload_def M 1 2 3 4 5 0)
  change ∀ v, M.mem v Z ↔ M.mem v U ∧ PayloadAt M D M.omega κ n mode v at cut
  refine ⟨Z,fun v => ⟨fun hv => ((cut v).mp hv).2,fun hv => (cut v).mpr ⟨?_,hv⟩⟩⟩
  rcases hv with ⟨w,q,rfl,hq,a,b,j,l,r,s,w₁,w₂,w₃,w₄,w₅,h₀,h₁,h₂,h₃,h₄,h₅,ha,hb,hj,hl,hr,hs⟩
  rw [h₀,h₁,h₂,h₃,h₄,h₅]
  have jr : M.mem j (M.power N) := (M.laws.power_spec _ _).mpr fun _ h =>
    let ⟨i,hi,eq⟩ := hj.1 _ h
    (np _).mpr ⟨i,_,hi,(hj.2 _ hi).1,eq⟩
  have lr : M.mem l (M.power N) := (M.laws.power_spec _ _).mpr fun _ h =>
    let ⟨i,hi,eq⟩ := hl.1 _ h
    (np _).mpr ⟨i,_,hi,(hl.2 _ hi).1,eq⟩
  have rr : M.mem r (M.power J) := (M.laws.power_spec _ _).mpr fun _ h =>
    let ⟨i,hi,eq⟩ := hr.1 _ h
    (jp _).mpr ⟨i,_,hi,(hr.2 _ hi).1,eq⟩
  have sr : M.mem s (M.power J) := (M.laws.power_spec _ _).mpr fun _ h =>
    let ⟨i,hi,eq⟩ := hs.1 _ h
    (jp _).mpr ⟨i,_,hi,(hs.2 _ hi).1,eq⟩
  have hp := (p0 _).mpr ⟨r,s,rr,sr,rfl⟩
  have hlp := (q0 _).mpr ⟨l,_,lr,hp,rfl⟩
  have hh := (q1 _).mpr ⟨j,_,jr,hlp,rfl⟩
  have hb' := (r0 _).mpr ⟨b,_,(M.laws.power_spec _ _).mpr hb,hh,rfl⟩
  have ha' := (s0 _).mpr ⟨a,_,(M.laws.power_spec _ _).mpr ha,hb',rfl⟩
  have hm : M.mem mode (M.singleton mode) := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  exact (u0 _).mpr ⟨q,_,hq,(t0 _).mpr ⟨mode,_,hm,ha',rfl⟩,rfl⟩

end IU13B1.RankClock
