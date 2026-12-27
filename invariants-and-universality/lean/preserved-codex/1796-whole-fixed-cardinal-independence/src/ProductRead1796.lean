import CohenTables1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {G H : GroupCode M} {l n t z f a A B : M.obj}

def ReadAlong (M : ZFCModel.{0}) (l f t : M.obj) :=
  ∀ i x y, M.atPair l i x → M.atPair f x y → M.atPair t i y

theorem along (u : M.Map l n A) (v : M.Map f A B) (w : M.Map t n B) :
    ReadAlong M l f t ↔ ∀ i, M.mem i n → M.app t i = M.app f (M.app l i) := by
  constructor
  · exact fun h i hi => map_at w (h _ _ _ (u.2 _ hi).2 (v.2 _ (u.2 _ hi).1).2)
  intro h i x y p q
  have hi := (pair_domain u p).1
  have e := h _ hi
  rw [map_at u p,map_at v q] at e
  exact e ▸ (w.2 _ hi).2

theorem word_map (g : Hom G H f) (hn : M.mem n M.omega) (u : M.Map l n G.carrier)
    (v : WordValue G l n z) :
    ∃ m, M.Map m n H.carrier ∧ ReadAlong M l f m ∧ WordValue H m n (M.app f z) := by
  obtain ⟨m,b,c⟩ := precompose u g.1
  obtain ⟨p,w,k⟩ := v
  obtain ⟨q,j,r⟩ := precompose w.map g.1
  refine ⟨_,b,(along u g.1 b).mpr c,q,⟨j,?_,?_⟩,?_⟩
  · have h : M.mem M.empty (M.succ n) := by
      rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 (M.laws.infinity.1.2 _ hn) with e|e|e
      · exact (succ_ne M _ e.symm).elim
      · exact e
      · exact (M.laws.empty_spec _ e).elim
    rw [r _ h,w.start,g.2.1]
  · intro i hi
    have a : M.mem i (M.succ n) := (M.mem_succ _ _).mpr (.inl hi)
    have si : M.mem (M.succ i) (M.succ n) := by
      have b := M.laws.infinity.1.2 _ (M.omega_ord.1 _ hn _ hi)
      rcases M.omega_ord.2.2 _ _ b hn with e|e|e
      · exact (M.mem_succ _ _).mpr (.inr e)
      · exact (M.mem_succ _ _).mpr (.inl e)
      · rcases (M.mem_succ _ _).mp e with d|d
        · exact (not_self _ _ (M.omega_ord.2.1 _ hn _ hi _ d)).elim
        exact (not_self _ _ (d ▸ hi)).elim
    rw [r _ si,r _ a,c _ hi,w.step _ hi]
    exact g.2.2 _ _ (w.map.2 _ a).1 (u.2 _ hi).1
  · have i := (pair_domain w.map k).1
    have e := (r _ i).trans (congrArg (M.app f) (map_at w.map k))
    exact e ▸ (j.2 _ i).2

theorem word_mem (v : WordValue G l n z) : M.mem z G.carrier := by
  obtain ⟨_,w,k⟩ := v
  exact (pair_domain w.map k).2

theorem word_unique {q : M.obj} (hn : M.mem n M.omega) (m : M.Map l n G.carrier)
    (p : WordValue G l n z) (v : WordValue G l n q) : z = q := by
  obtain ⟨_,_,j⟩ := word_value_unique G hn m
  exact (j _ p).trans (j _ v).symm

theorem same_length {m : M.obj} (u : M.Map t n A) (v : M.Map t m B) : n = m := by
  apply M.laws.ext
  exact fun _ => ⟨fun h => (pair_domain v (u.2 _ h).2).1,
    fun h => (pair_domain u (v.2 _ h).2).1⟩

end IU1796.Lower
