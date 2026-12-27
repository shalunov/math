import PowerPairs1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {G H : GroupCode M} {x y z p q n m i j a b D L F K : M.obj}
variable {v s l r u w A B C : M.obj}

theorem Coupled.relation (c : Coupled G H x y F K D) :
    ∃ R, M.Rel G.carrier H.carrier R (Paired G H F K D) := by
  obtain ⟨R,t⟩ := M.relate G.carrier H.carrier (push D (push F (push K (push G.mul (M.env H.mul)))))
    (fun w => ∃ i j a b z v, M.mem i (w 2) ∧ M.mem j (w 2) ∧
      M.atPair (w 3) i a ∧ M.atPair (w 3) j b ∧ M.atPair (w 4) i z ∧ M.atPair (w 4) j v ∧
      Ground.Mult M (w 5) (w 0) a b ∧ Ground.Mult M (w 6) (w 1) z v)
    (by unfold Ground.Mult; sets16410)
  change M.Rel G.carrier H.carrier R (fun l r => ∃ i j a b z v, M.mem i D ∧ M.mem j D ∧
    M.atPair F i a ∧ M.atPair F j b ∧ M.atPair K i z ∧ M.atPair K j v ∧
    Ground.Mult M G.mul l a b ∧ Ground.Mult M H.mul r z v) at t
  refine ⟨R,t.1,?_⟩
  intro l r hl hr
  rw [t.2 _ _ hl hr]
  constructor
  · rintro ⟨i,j,a,b,z,v,hi,hj,p,q,u,w,m,n⟩
    obtain rfl := map_at c.left.map p
    obtain rfl := map_at c.left.map q
    obtain rfl := map_at c.right.map u
    obtain rfl := map_at c.right.map w
    exact ⟨_,_,hi,hj,(mult_iff G hl (c.left.mem (c.sub _ hi))).mp m,
      (mult_iff H hr (c.right.mem (c.sub _ hi))).mp n⟩
  rintro ⟨i,j,hi,hj,p,q⟩
  exact ⟨_,_,_,_,_,_,hi,hj,(c.left.map.2 _ (c.sub _ hi)).2,(c.left.map.2 _ (c.sub _ hj)).2,
    (c.right.map.2 _ (c.sub _ hi)).2,(c.right.map.2 _ (c.sub _ hj)).2,
    (mult_iff G hl (c.left.mem (c.sub _ hi))).mpr p,(mult_iff H hr (c.right.mem (c.sub _ hi))).mpr q⟩

theorem Coupled.scan (c : Coupled G H x y F K D) (hn : M.mem n M.omega)
    (g : WordScan G l n u) (h : WordScan H r n w)
    (letters : ∀ i, M.mem i n →
      (M.app l i = G.id ∧ M.app r i = H.id) ∨ (M.app l i = x ∧ M.app r i = y) ∨
      (M.app l i = G.inverse x ∧ M.app r i = H.inverse y)) :
    Paired G H F K D (M.app u n) (M.app w n) := by
  obtain ⟨R,t⟩ := c.relation
  let code (i : M.obj) := ∀ a b, M.atPair u i a → M.atPair w i b → M.atPair R a b
  have read (i) (hi : M.mem i (M.succ n)) :
      code i ↔ Paired G H F K D (M.app u i) (M.app w i) := by
    rw [← t.2 _ _ (g.map.2 _ hi).1 (h.map.2 _ hi).1]
    exact ⟨fun a => a _ _ (g.map.2 _ hi).2 (h.map.2 _ hi).2,
      fun a _ _ p q => by rw [← map_at g.map p,← map_at h.map q]; exact a⟩
  have all : ∀ i, M.mem i M.omega → M.mem i (M.succ n) → code i := by
    refine M.induct (push (M.succ n) (push u (push w (M.env R))))
      (fun z => M.mem (z 0) (z 1) → ∀ a b, M.atPair (z 2) (z 0) a →
        M.atPair (z 3) (z 0) b → M.atPair (z 4) a b) (by sets16410) ?_ ?_
    · intro i
      apply (read M.empty i).mpr
      rw [g.start,h.start]
      exact c.unit
    intro i _ ih hi
    have j := pred_lt hn hi
    have k := (M.mem_succ _ _).mpr (.inl j)
    have a := (g.map.2 _ k).1
    have b := (h.map.2 _ k).1
    have r' := (read _ k).mp (ih k)
    apply (read (M.succ i) hi).mpr
    rw [g.step _ j,h.step _ j]
    rcases letters _ j with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩ <;> rw [e,f]
    · rw [GroupCode.prod,GroupCode.prod,(G.unit_law _ a).2,(H.unit_law _ b).2]
      exact r'
    · exact c.advance a b r'
    exact c.retreat a b r'
  have last := (M.mem_succ n n).mpr (.inr rfl)
  exact (read _ last).mp (all n hn last)

end IU1796.Lower
