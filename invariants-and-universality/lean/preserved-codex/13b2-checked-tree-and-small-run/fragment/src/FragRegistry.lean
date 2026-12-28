import FragApplication
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open FirstTrace IU11121.Forcing
variable {l : List Formula} {p q r F E : V.obj}

open StemCode FixLabels
variable {π e d r B₀ R I N : V.obj} {W : Stock V}

namespace Collapse
variable (u : Collapse V H A T f l)
include u

theorem grid (k : Grid V π) (m : V.mem π A) : V.app f π = π := by
  obtain ⟨P,t,w,_⟩ := k
  apply u.fixed m (count_map w (V.omega_square t))
  intro z n j
  obtain ⟨b,h,rfl⟩ := w.1 _ n
  obtain ⟨x,y,a,c,rfl⟩ := (t _).mp h
  rw [u.ordered j,u.ordered (u.unpack j).1,u.digit a,u.digit c,u.digit (w.2 _ h).1]

theorem rows (k : Roster V B₀ R) (w : V.sub B₀ W.Q) (m : V.mem R A) :
    V.app f R = R := by
  rcases k with ⟨_,rfl⟩|⟨b,_⟩
  · exact u.digit (x := V.empty) V.laws.infinity.1.1
  apply u.fixed m (count_map b (V.refl_bound _))
  intro z n j
  obtain ⟨i,h,rfl⟩ := b.1 _ n
  rw [u.ordered j,u.digit h,u.second (W := W) (w _ (b.2 _ h).1) (u.unpack j).2]

theorem hands (w : Support W B₀ R I X) (m : V.mem I A) : V.app f I = I :=
  u.fixed m w.small fun _ h j => u.hand_fixed (W := W) (w.hands _ h) j

theorem scope (w : Support W B₀ R I X) (m : V.mem X A) : V.app f X = X :=
  u.fixed m w.count fun _ h j => u.real (w.reals _ h) j

theorem decoded (k : Decoder V W.Q π e d) (s : Stored W π e d r B₀ R)
    (a : V.mem d A) (b : V.mem r A) (c : V.mem R A) :
    V.atPair (V.app f d) r R ∧ V.app (V.app f d) r = R := by
  obtain ⟨_,_,map⟩ := k.1
  have t := (u.graph_entry a b c).mpr s.pair
  rw [u.real s.real b,u.rows (W := W) s.roster s.sub c] at t
  refine ⟨t,V.laws.application _ _ _ t ?_⟩
  intro z w
  obtain ⟨j,m,n,q⟩ := (u.graph.image a).mp w
  obtain ⟨i,h,rfl⟩ := map.1 _ n
  rw [u.ordered m,u.real h (u.unpack m).1] at q
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) q
  rw [s.decode,u.rows (W := W) s.roster s.sub c]
end Collapse

end IU13B2.Dyadic.Fragment
