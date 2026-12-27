import RowBudget1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {d b n A B C : M.obj}

theorem pair_union (M : ZFCModel.{0}) (A B x : M.obj) :
    M.mem x (M.sUnion (M.pair A B)) ↔ M.mem x A ∨ M.mem x B := by
  rw [M.laws.union_spec]
  constructor
  · rintro ⟨t,ht,h⟩
    rcases (M.laws.pair_spec _ _ _).mp ht with rfl|rfl
    · exact .inl h
    exact .inr h
  exact fun h => h.elim (fun u => ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),u⟩)
    (fun u => ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),u⟩)

theorem union_charge (u : M.AtMost A C) (v : M.AtMost B C) (r : DoubleRoom M d b)
    (s : Fits M b n C) : Fits M d n (M.sUnion (M.pair A B)) := by
  obtain ⟨i,f,l⟩ := u
  obtain ⟨j,g,k⟩ := v
  obtain ⟨_,P,p,m,h,t⟩ := r
  obtain ⟨Q,q,le⟩ := s
  obtain ⟨D,z⟩ := M.cartesian d (M.sUnion (M.pair A B))
  refine ⟨_,z,ZFCModel.trans (B := Q) ?_ le⟩
  obtain ⟨R,o⟩ := M.relate D Q (push m (push i (push j (push M.empty (M.env M.one)))))
    (fun w => ∃ x y a c e u, w 0 = M.ordered x y ∧ w 1 = M.ordered e u ∧
      a = M.ordered x c ∧ M.atPair (w 2) a e ∧
      ((c = w 5 ∧ M.atPair (w 3) y u) ∨ (c = w 6 ∧ M.atPair (w 4) y u))) (by sets16410)
  change M.Rel D Q R (fun y w => ∃ x v a c e u, y = M.ordered x v ∧ w = M.ordered e u ∧
    a = M.ordered x c ∧ M.atPair m a e ∧
    ((c = M.empty ∧ M.atPair i v u) ∨ (c = M.one ∧ M.atPair j v u))) at o
  apply disjoint_codes o
  · intro y hy
    obtain ⟨x,v,hx,hv,rfl⟩ := (z _).mp hy
    rcases (pair_union _ _ _ _).mp hv with a|a
    · have e := h.2 _ (prod_hit p hx (empty_two M))
      exact ⟨_,prod_hit q e.1 (f.2 _ a).1,_,_,_,_,_,_,rfl,rfl,rfl,e.2,.inl ⟨rfl,(f.2 _ a).2⟩⟩
    have e := h.2 _ (prod_hit p hx (one_two M))
    exact ⟨_,prod_hit q e.1 (g.2 _ a).1,_,_,_,_,_,_,rfl,rfl,rfl,e.2,.inr ⟨rfl,(g.2 _ a).2⟩⟩
  rintro y w a _ _ _ ⟨x,v,_,c,e,u,rfl,rfl,rfl,hm,hi⟩
    ⟨x',v',_,c',e',u',rfl,E,rfl,hm',hi'⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj E
  obtain ⟨rfl,rfl⟩ := ordered_inj (t _ _ (pair_domain h hm).1
    (pair_domain h hm').1 ((map_at h hm).trans (map_at h hm').symm))
  apply congrArg (M.ordered _)
  rcases hi with ⟨b,l'⟩|⟨b,l'⟩ <;> rcases hi' with ⟨b',k'⟩|⟨b',k'⟩
  · exact l _ _ (pair_domain f l').1 (pair_domain f k').1 ((map_at f l').trans (map_at f k').symm)
  · exact (succ_ne M _ (b'.symm.trans b)).elim
  · exact (succ_ne M _ (b.symm.trans b')).elim
  exact k _ _ (pair_domain g l').1 (pair_domain g k').1 ((map_at g l').trans (map_at g k').symm)

theorem Fits.combine (s : Fits M b n A) (t : Fits M b n B) (r : DoubleRoom M d b) :
    Fits M d n (M.sUnion (M.pair A B)) := by
  rcases compare_sets M A B with j|j
  · exact union_charge j (M.refl_bound _) r t
  exact union_charge (M.refl_bound _) j r s

end IU1796.Lower
