import IU11122PointTierGraph

set_option maxHeartbeats 8500000
set_option maxRecDepth 3200
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {S c η T F B n z q u : V.obj}

/-- A member p/d of a nonempty mass cut puts 1/(2d) strictly below
that member. The witness d belongs to the model's omega. -/
theorem nonempty_reciprocal_iff (cut : Cut V.toSets u) :
    u ≠ V.empty ↔ ∃ m : N V, 0 < m ∧ V.mem (frac 1 m) u := by
  constructor
  · intro ne
    obtain ⟨q,mq⟩ := inhabited_of_ne (V := V) ne
    obtain ⟨p,d,hp,hd,rfl⟩ := read_pos (cut.2.1 q mq).1
    have hm : 0 < 2*d := by rw [two_mul]; exact add_pos hd hd
    have lt : 1*d < p*(2*d) := calc
      _ = d := one_mul _
      _ < 2*d := by rw [two_mul]; exact plus_incr d hd
      _ = 1*(2*d) := (one_mul _).symm
      _ ≤ p*(2*d) := mul_le_mul_of_nonneg_right (ge_one hp) hm.le
    exact ⟨_,hm,cut.2.2 _ _ (positive N.one_pos hm) mq ((frac_lt hm hd).mpr lt)⟩
  rintro ⟨_,_,mem⟩
  exact nonempty_set (M := V) mem

/-- Separate the union in S with graph witnesses from this F.
The resulting membership law quantifies over all of V.omega. -/
theorem point_tier_union (map : V.Map F V.omega (V.power S)) :
    ∃ B, ∀ z, V.mem z B ↔ ∃ n, V.mem n V.omega ∧ V.mem z (V.app F n) := by
  obtain ⟨B,h⟩ := V.cut S (push V.omega (V.env F)) (fun s =>
    ∃ n T, V.mem n (s 1) ∧ V.atPair (s 2) n T ∧ V.mem (s 0) T) (by int16410)
  refine ⟨B,fun z => (h z).trans ?_⟩
  constructor
  · rintro ⟨_,n,T,mn,nt,mem⟩
    change V.atPair F n T at nt
    exact ⟨n,mn,by rw [map_at map nt]; exact mem⟩
  rintro ⟨n,mn,mem⟩
  have row := map.2 n mn
  exact ⟨(V.laws.power_spec _ _).mp row.1 _ mem,n,_,mn,row.2,mem⟩

/-- The roster union consists precisely of the positive point masses
of the given probability. The initial row contributes no points. -/
theorem point_tier_union_iff (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (pr : Probability V.toSets S c η)
    (init : V.app F V.empty = V.empty)
    (read : ∀ m : N V, 0 < m → ∀ z, V.mem z (V.app F m.val) ↔
      V.mem z S ∧ V.mem (frac 1 m) (V.app η (V.singleton z)))
    (un : ∀ z, V.mem z B ↔ ∃ n, V.mem n V.omega ∧ V.mem z (V.app F n)) :
    ∀ z, V.mem z B ↔ V.mem z S ∧ V.app η (V.singleton z) ≠ V.empty := by
  intro z
  rw [un z]
  constructor
  · rintro ⟨n,mn,mem⟩
    have ne : n ≠ V.empty := by
      intro e
      rw [e,init] at mem
      exact V.laws.empty_spec _ mem
    obtain ⟨sz,mq⟩ := (read ⟨n,mn⟩ (N.pos.mpr ne) z).mp mem
    exact ⟨sz,nonempty_set (M := V) mq⟩
  rintro ⟨sz,ne⟩
  have cut := pr.2.2.1 _ (signed_singleton hs rc sz)
  obtain ⟨m,hm,mq⟩ := (nonempty_reciprocal_iff cut).mp ne
  exact ⟨_,m.num,(read m hm z).mpr ⟨sz,mq⟩⟩

end
end IU11122
