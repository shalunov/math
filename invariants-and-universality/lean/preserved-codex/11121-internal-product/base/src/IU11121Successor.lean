import IU11121Cardinal
/-! Least omitted infinite cardinal in a possibly externally ill-founded model. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 2048
open IU16410 IU16410.CohenRealization IU16410.CohenRealization.Weak
namespace IU11121.Extension
variable {M : Sets.{0}}

def Infinite (M : Sets.{0}) (w x : M.obj) : Prop := M.Card x ∧ (x = w ∨ M.mem w x)

theorem dInfinite (L : ValOperations M) (w x : Nat) :
    D M (fun s => Infinite M (s w) (s x)) :=
  (dCard L x).both ((D.equal M x w).either (D.atom M w x))

theorem larger (L : Basic M) (b : M.obj) :
    ∃ c, M.InfiniteCard c ∧ ¬ M.mem c b := by
  by_cases h : M.mem M.omega b
  · obtain ⟨c,hc,no⟩ := diagonal L (M.sUnion b)
    have n : ¬ M.mem c b :=
      fun e => no fun x hx => (L.union_spec b x).mpr ⟨_,e,hx⟩
    refine ⟨c,⟨hc,?_⟩,n⟩
    rcases weak_compare_ord L.toFragment hc.1 L.om.1 with e|cw|wc
    · exact .inl e
    · exact (no fun x hx => (L.union_spec b x).mpr ⟨_,h,L.om.1.1 c cw x hx⟩).elim
    · exact .inr wc
  exact ⟨_,⟨L.om,.inl rfl⟩,h⟩

theorem omitted (L : Basic M) (b : M.obj) :
    ∃ c, M.InfiniteCard c ∧ ¬ M.mem c b ∧
      ∀ d, M.InfiniteCard d → M.mem d c → M.mem d b := by
  obtain ⟨c,hc,no⟩ := larger L b
  let law := L.toFragment
  obtain ⟨T,t⟩ := cut law (M.succ c) (push M.omega (env b)) _
    ((dInfinite L.toValOperations 1 0).both (D.atom M 0 2).neg)
  have read (x) : M.mem x T ↔ M.mem x (M.succ c) ∧ M.InfiniteCard x ∧ ¬ M.mem x b := t x
  obtain ⟨a,ha,min⟩ := L.foundation _ (nonempty_ne law ((read c).mpr
    ⟨(weak_mem_succ law _ _).mpr (.inr rfl),hc,no⟩))
  obtain ⟨ac,ia,na⟩ := (read a).mp ha
  refine ⟨a,ia,na,fun d hd da => ?_⟩
  by_contra nb
  apply min d da
  apply (read d).mpr
  refine ⟨(weak_mem_succ law _ _).mpr (.inl ?_),hd,nb⟩
  exact ((weak_mem_succ law _ _).mp ac).elim (fun h => hc.1.1.1 a h d da) (fun h => h ▸ da)

theorem next_exists (L : Basic M) {a : M.obj} (ha : M.InfiniteCard a) :
    ∃ b, M.Next a b ∧ M.InfiniteCard b := by
  let law := L.toFragment
  obtain ⟨b,hb,na,cover⟩ := omitted L (M.succ a)
  have ab : M.mem a b := by
    rcases weak_compare_ord law ha.1.1 hb.1.1 with e|h|h
    · exact (na ((weak_mem_succ law _ _).mpr (.inr e.symm))).elim
    · exact h
    · exact (na ((weak_mem_succ law _ _).mpr (.inl h))).elim
  refine ⟨b,⟨hb.1,ab,?_⟩,hb⟩
  intro c hc ac
  rcases weak_compare_ord law hb.1.1 hc.1 with e|h|h
  · exact .inl e
  · exact .inr h
  · have ic : M.InfiniteCard c := ⟨hc,.inr (ha.2.elim (fun e => e ▸ ac)
      (fun m => hc.1.1 _ ac _ m))⟩
    apply (not_self law c).elim
    exact ((weak_mem_succ law _ _).mp (cover c ic h)).elim
      (fun ca => hc.1.1 _ ac _ ca) (fun e => e.symm ▸ ac)

end IU11121.Extension
