import StemBits
/-! Recovery of every entry, including its exact row number. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.StemCode
variable {V : ZFCModel.{0}}

variable {Q π f D R r i q c : V.obj}

theorem row_bits (p : Book V Q π f) (l : Roster V D R)
    (w : Written V π f R r) (hi : V.mem i V.omega)
    (a : V.atPair R i q) (b : V.atPair f q c) :
    Bit V π r i V.empty ∧
      ∀ j, V.mem j V.omega → (Bit V π r i (V.succ j) ↔ V.mem j c) := by
  refine ⟨(w _ _ hi V.laws.infinity.1.1).mpr ⟨q,c,a,b,.inl rfl⟩,?_⟩
  intro j hj
  rw [w _ _ hi (V.laws.infinity.1.2 _ hj)]
  constructor
  · rintro ⟨x,y,u,v,h⟩
    obtain rfl := l.unique a u
    obtain rfl := (map_at p.2.1 b).symm.trans (map_at p.2.1 v)
    rcases h with e | ⟨k,e,hk⟩
    · exact (V.succ_ne _ e).elim
    have o := (V.laws.power_spec _ _).mp (pair_domain p.2.1 b).2 _ hk
    exact (V.succ_inj hj o e).symm ▸ hk
  · exact fun h => ⟨_,_,a,b,.inr ⟨_,rfl,h⟩⟩

theorem read_entry (p : Book V Q π f) (s : V.sub D Q) (l : Roster V D R)
    (w : Written V π f R r) (hi : V.mem i V.omega) (hq : V.mem q Q) :
    Read V V.omega V.empty (C V) π f r i q ↔ V.atPair R i q := by
  rw [read_iff]
  constructor
  · rintro ⟨bit,d,hd,b,eq⟩
    obtain ⟨x,y,a,v,_⟩ := (w _ _ hi V.laws.infinity.1.1).mp bit
    have m := p.2.1
    obtain ⟨hx,hy⟩ := pair_domain m v
    have e := (row_bits p l w hi a v).2
    have u : y = d := by
      apply V.laws.ext
      intro j
      exact ⟨fun h => (eq _ ((V.laws.power_spec _ _).mp hy _ h)).mp
        ((e _ ((V.laws.power_spec _ _).mp hy _ h)).mpr h),
        fun h => (e _ ((V.laws.power_spec _ _).mp hd _ h)).mp
        ((eq _ ((V.laws.power_spec _ _).mp hd _ h)).mpr h)⟩
    have same := p.2.2 x q hx hq ((map_at m v).trans (u.trans (map_at m b).symm))
    exact same ▸ a
  · intro a
    have h := s q ((l.range_eq _).mpr ⟨i,hi,a⟩)
    obtain ⟨hc,b⟩ := p.2.1.2 _ h
    obtain ⟨u,v⟩ := row_bits p l w hi a b
    exact ⟨u,_,hc,b,v⟩

end IU13B2.Dyadic.StemCode
