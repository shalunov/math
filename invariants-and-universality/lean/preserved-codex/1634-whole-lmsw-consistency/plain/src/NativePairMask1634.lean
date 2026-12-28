import NativePairCodes1634

/-! Compare two inner intersections using the shared outer lock. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}
variable {v : Scale V} {D : Orders v}

def Safe (D : Orders v) (p : V.obj) := D.plain.valid p ∧ Normal V p

def Shared (V : ZFCModel.{0}) (p q : V.obj) :=
  ∀ i j, V.mem i (dom V p) → V.mem j (dom V p) →
    V.mem i (dom V q) → V.mem j (dom V q) → i ≠ j → chosen V p i j = chosen V q i j

theorem Shared.symm (h : Shared V p q) : Shared V q p :=
  fun _ _ i j r s n => (h _ _ r s i j n).symm

theorem old_meet (h : Refines (Outer v) (upper V p) (upper V q)) (g : Normal V q)
    {i j} (hi : V.mem i (dom V q)) (hj : V.mem j (dom V q)) (ne : i ≠ j) :
    united V p i j = united V q i j := by
  apply V.laws.ext
  intro t
  unfold united
  rw [meetRow_iff,meetRow_iff]
  exact and_congr_right fun w => (row_le h).2.2 i j (g _ hi) (g _ hj) ne t w

def pairBit (V : ZFCModel.{0}) (F p z n : V.obj) :=
  V.mem n (V.ev (V.ev F (united V p (π₀ V z) (π₁ V z))) (chosen V p (π₀ V z) (π₁ V z)))

theorem pairBitDP (V : ZFCModel.{0}) (F : V.obj) : Internal3 V (pairBit V F) := by
  intro Z C p z n x t b
  have i := fieldDF V false t
  have j := fieldDF V true t
  exact DP.mem b (((DF.const _ F).ev
    (meetRowDF (fieldDF V true (argDF V x)) i j)).ev (meetRowDF (fieldDF V true (resDF V x)) i j))

def active (V : ZFCModel.{0}) (p z : V.obj) :=
  V.mem (π₀ V z) (dom V p) ∧ V.mem (π₁ V z) (dom V p) ∧ z = V.ordered (π₀ V z) (π₁ V z)

theorem domDF (V : ZFCModel.{0}) : InternalFn V (dom V) :=
  fun i => fieldDF V false (resDF V i)

theorem ptsDF (V : ZFCModel.{0}) : InternalFn V (pts V) :=
  fun i => fieldDF V true (resDF V i)

theorem activeDP (V : ZFCModel.{0}) : Internal2 V (active V) := by
  intro Z C p z x t
  have i := fieldDF V false t
  have j := fieldDF V true t
  exact (DP.mem i (domDF V x)).both ((DP.mem j (domDF V x)).both (DP.eq t (i.ordered j)))

theorem pair_mask (D : Orders v) :
    ∃ m : Mask V V.omega (Safe D), ∀ p q, Safe D p → Safe D q →
      Comparable (Outer v) (upper V p) (upper V q) → m.Fits p q → Shared V p q := by
  obtain ⟨F,f⟩ := pair_codes v
  obtain ⟨W,w⟩ := V.cartesian v.c v.c
  have ik : V.InfiniteCard V.omega := ⟨V.omega_card,.inl rfl⟩
  obtain ⟨m,j⟩ := bit_mask ik (Safe D) W _ (activeDP V) (by
    intro p hp
    have d := (row_data ik V.laws.omegaOne_spec (pieces hp.1).inner).dom
    obtain ⟨X,x⟩ := V.cartesian (dom V p) (dom V p)
    exact ⟨X,product_low x ik d d,fun t h => (x _).mpr ⟨_,_,h.1,h.2.1,h.2.2⟩⟩) _ (pairBitDP V F)
  refine ⟨m,?_⟩
  intro p q hp hq comp ok i l u r s t ne
  have sub := (row_data ik V.laws.omegaOne_spec (pieces hp.1).inner).sub
  have g := j _ _ ok _ ((w _).mpr ⟨i,l,sub _ u,sub _ r,rfl⟩)
    (by simp only [active,π₀_pair,π₁_pair]; exact ⟨u,r,trivial⟩)
    (by simp only [active,π₀_pair,π₁_pair]; exact ⟨s,t,trivial⟩)
  have eq : united V p i l = united V q i l :=
    comp.elim (fun h => old_meet h hq.2 s t ne) (fun h => (old_meet h hp.2 u r ne).symm)
  obtain ⟨Y,y,b,h,a⟩ := meet_code f hp.1 i l
  obtain ⟨Z,z,_,_,c⟩ := meet_code f hq.1 i l
  have d := (y (chosen V q i l)).mpr (by rw [eq]; exact (z _).mp c)
  simp only [pairBit,π₀_pair,π₁_pair,←eq] at g
  apply h _ _ a d
  apply V.laws.ext
  intro n
  by_cases hn : V.mem n V.omega
  · exact g _ hn
  exact iff_of_false (fun j => hn ((V.laws.power_spec _ _).mp (ev_mem b a) _ j))
    (fun j => hn ((V.laws.power_spec _ _).mp (ev_mem b d) _ j))

end Lock
end
end IU1634.Native
