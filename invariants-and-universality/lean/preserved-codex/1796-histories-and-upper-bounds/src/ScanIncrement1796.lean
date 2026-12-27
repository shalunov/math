import CutAddition1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R Z f n j b d v u w e z : M.obj}

def Seen (M : ZFCModel.{0}) (j i z : M.obj) := ∃ k, M.mem k i ∧ M.atPair j k z

theorem scan_increment (a : RealOp M Q R f Radius.sum) (c : CutLine M Q R)
    (hn : M.mem n M.omega) (m : M.Map j n Z) (h : M.InjOn j n)
    (l : M.Map b Z R) (r : M.Map d Z R) (hv : M.mem v R)
    (p : Accumulates M M.empty M.omega Q R f n j b u)
    (q : Accumulates M M.empty M.omega Q R f n j d w)
    (eq : ∀ i, M.mem i n → M.app d (M.app j i) =
      if M.app j i = z then joinVal M f (M.app b (M.app j i)) v else M.app b (M.app j i)) :
    (Seen M j n z → M.app w n = joinVal M f (M.app u n) v) ∧
    (¬Seen M j n z → M.app w n = M.app u n) := by
  let good i := M.sub i n → ∀ x y, M.atPair u i x → M.atPair w i y →
    (Seen M j i z → Mult M f x v y) ∧ (¬Seen M j i z → y = x)
  have steps : ∀ i, M.mem i M.omega → good i := by
    refine M.induct (push n (push j (push z (push u (push w (push f (M.env v)))))))
      (fun s => M.sub (s 0) (s 1) → ∀ x y, M.atPair (s 4) (s 0) x → M.atPair (s 5) (s 0) y →
        (Seen M (s 2) (s 0) (s 3) → Mult M (s 6) x (s 7) y) ∧
        (¬Seen M (s 2) (s 0) (s 3) → y = x)) (by unfold Seen Mult; sets16410) ?_ ?_
    · change good M.empty
      intro _ x y hx hy
      exact ⟨fun ⟨_,k,_⟩ => (M.laws.empty_spec _ k).elim,fun _ => by
        rw [← map_at p.1 hx,← map_at q.1 hy,map_at p.1 p.2.1,map_at q.1 q.2.1]⟩
    intro i hi ih
    change good i at ih
    change good (M.succ i)
    intro sub x y hx hy
    have k := sub i ((M.mem_succ _ _).mpr (.inr rfl))
    have d0 : M.sub i n := fun _ e => sub _ ((M.mem_succ _ _).mpr (.inl e))
    have old := ih d0 _ _ (p.1.2 _ hi).2 (q.1.2 _ hi).2
    have o := (p.1.2 _ hi).1
    have t := (l.2 _ (m.2 _ k).1).1
    have nxt : Seen M j (M.succ i) z ↔ Seen M j i z ∨ M.app j i = z := by
      constructor
      · rintro ⟨g,hg,bg⟩
        rcases (M.mem_succ _ _).mp hg with b'|rfl
        · exact .inl ⟨g,b',bg⟩
        · exact .inr (map_at m bg)
      rintro (⟨g,hg,bg⟩|rfl)
      · exact ⟨g,(M.mem_succ _ _).mpr (.inl hg),bg⟩
      · exact ⟨i,(M.mem_succ _ _).mpr (.inr rfl),(m.2 _ k).2⟩
    rw [nxt,← map_at p.1 hx,← map_at q.1 hy,p.step a m l k hi,q.step a m r k hi,
      a.read (a.closed o t) hv,eq _ k]
    by_cases atz : M.app j i = z
    · have no : ¬Seen M j i z := by
        rintro ⟨g,hg,bg⟩
        exact not_self M i ((h _ _ (d0 _ hg) k ((map_at m bg).trans atz.symm)) ▸ hg)
      refine ⟨fun _ => ?_,fun e' => (e' (.inr atz)).elim⟩
      rw [ite_eq_left atz,old.2 no,a.add_comm c o t,a.add_switch c t o hv,
        a.add_comm c (a.closed t hv) o]
    rw [ite_eq_right atz]
    refine ⟨fun e' => ?_,fun no => by rw [old.2 (fun k' => no (.inl k'))]⟩
    rw [← (a.read o hv).mp (old.1 (e'.resolve_right atz)),a.add_switch c o t hv]
  have t := steps _ hn (fun _ h' => h') _ _ (p.1.2 _ hn).2 (q.1.2 _ hn).2
  exact ⟨fun i => ((a.read (p.1.2 _ hn).1 hv).mp (t.1 i)).symm,t.2⟩

end IU1796.History
