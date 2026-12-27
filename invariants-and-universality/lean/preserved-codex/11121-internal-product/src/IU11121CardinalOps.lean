import IU11121Refine
/-! Ordered arithmetic of the ground model's own finite cardinals. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
def N (V : ZFCModel.{0}) := {a : V.obj // V.mem a V.omega}

namespace N
def val (n : N V) : V.obj := n.1
theorem num (n : N V) : V.mem n.val V.omega := n.2
theorem finite (n : N V) : FiniteSet V n.val := finite_num V n.num
theorem ext {a b : N V} (e : a.val = b.val) : a = b := Subtype.ext e

instance : Zero (N V) := ⟨⟨V.empty,V.laws.infinity.1.1⟩⟩
instance : One (N V) := ⟨⟨V.one,V.laws.infinity.1.2 _ V.laws.infinity.1.1⟩⟩
instance : LinearOrder (N V) := by
  classical
  exact {
    le := fun a b => V.sub a.val b.val
    le_refl := fun _ _ h => h
    le_trans := fun _ _ _ h k => join_sub (V := V) h k
    le_antisymm := fun _ _ h k => ext (sub_eq (V := V) h k)
    le_total := fun a b => (V.omega_ord.2.2 _ _ a.num b.num).elim
      (fun e => .inl fun _ h => e ▸ h) (fun h => h.imp
        ((num_card V b.num).1.1 _) ((num_card V a.num).1.1 _))
    toDecidableLE := Classical.decRel _ }

theorem sub {a b : N V} : a ≤ b ↔ V.sub a.val b.val := Iff.rfl

theorem lt {a b : N V} : a < b ↔ V.mem a.val b.val := by
  constructor
  · intro h
    exact (ord_compare (M := V) (num_card V a.num).1 (num_card V b.num).1).resolve_left (not_le.mpr h)
  · intro h
    exact lt_of_not_ge fun l => not_self V _ (sub.mp l _ h)

theorem nonneg (a : N V) : 0 ≤ a := sub.mpr fun z hz => (V.laws.empty_spec z hz).elim

theorem pos {a : N V} : 0 < a ↔ a.val ≠ V.empty :=
  ⟨fun h e => h.ne' (ext e),fun h => lt_of_le_of_ne (nonneg a) (fun e => h (congrArg val e.symm))⟩

theorem one_pos : (0 : N V) < 1 := pos.mpr (Forcing.one_ne V.laws)
end N

def number (V : ZFCModel.{0}) (A : V.obj) : N V :=
  ⟨size V A,by
    by_cases h : FiniteSet V A
    · exact (size_spec h).1
    · unfold size
      rw [dite_eq_right h]
      exact V.laws.infinity.1.1⟩

theorem number_eq (ha : FiniteSet V a) (hb : FiniteSet V b) :
    V.Equinum a b ↔ number V a = number V b :=
  (count_eq ha hb).trans ⟨fun e => N.ext (a := number V a) (b := number V b) e,fun e => congrArg N.val e⟩

theorem number_le (ha : FiniteSet V a) (hb : FiniteSet V b) :
    V.AtMost a b ↔ number V a ≤ number V b := count_le ha hb

theorem number_val (n : N V) : number V n.val = n :=
  N.ext (count_eq_num n.finite n.num (antisymm (V.refl_bound _) (V.refl_bound _)))

theorem number_zero (V : ZFCModel.{0}) : number V V.empty = 0 := number_val 0

theorem inhabited_of_ne (h : a ≠ V.empty) : ∃ i, V.mem i a := by
  by_contra no
  exact h (empty_bound (V := V) fun i hi => (no ⟨i,hi⟩).elim)

theorem number_pos (ha : FiniteSet V a) : 0 < number V a ↔ ∃ i, V.mem i a := by
  constructor
  · intro h
    exact inhabited_of_ne (V := V) fun e => h.ne' (e.symm ▸ number_zero V)
  · rintro ⟨i,hi⟩
    have m := (size_spec ha).2
    obtain ⟨_,m,_⟩ := m
    exact N.pos.mpr (nonempty_set (M := V) (m.2 _ hi).1)

theorem strict_subset (hb : FiniteSet V b) (ab : V.sub a b) (ib : V.mem i b) (ia : ¬ V.mem i a) :
    number V a < number V b := by
  have ha := fin_sub hb ab
  obtain ⟨n,hn,f,m,inj,onto⟩ := ha
  have ae := count_eq_num (V := V) (a := a) ⟨n,hn,f,m,inj,onto⟩ hn ⟨f,m,inj,onto⟩
  have sub : V.sub (V.adjoin a i) b := fun z h =>
    ((V.adjoin_iff _ _ _).mp h).elim (ab z) (fun e => e.symm ▸ ib)
  obtain ⟨R,hR⟩ := V.relate (V.succ n) (V.adjoin a i) (push f (push n (V.env i)))
    (fun s => V.atPair (s 2) (s 1) (s 0) ∨ (s 0 = s 3 ∧ s 1 = s 4)) (by sets16410)
  change V.Rel (V.succ n) (V.adjoin a i) R
    (fun z y => V.atPair f y z ∨ (z = n ∧ y = i)) at hR
  have le : V.AtMost (V.succ n) (V.adjoin a i) := by
    apply disjoint_codes hR
    · intro z hz
      rcases (V.mem_succ _ _).mp hz with h|rfl
      · obtain ⟨w,hw,rfl⟩ := onto z h
        exact ⟨w,(V.adjoin_iff _ _ _).mpr (.inl hw),.inl (m.2 _ hw).2⟩
      exact ⟨i,(V.adjoin_iff _ _ _).mpr (.inr rfl),.inr ⟨rfl,rfl⟩⟩
    · rintro z w y _ _ _ (p|⟨rfl,rfl⟩) (q|⟨rfl,ey⟩)
      · exact (map_at m p).symm.trans (map_at m q)
      · exact (ia (ey ▸ (pair_domain m p).1)).elim
      · exact (ia (pair_domain m q).1).elim
      · rfl
  let k : N V := ⟨V.succ n,V.laws.infinity.1.2 _ hn⟩
  have l := (number_le k.finite hb).mp (ZFCModel.trans le (sub_bound sub))
  rw [number_val] at l
  have e : (number V a).val = n := ae
  exact lt_of_lt_of_le (b := k) (N.lt.mpr ((V.mem_succ _ _).mpr (.inr e))) l

end
end IU11121.ProductSpace
