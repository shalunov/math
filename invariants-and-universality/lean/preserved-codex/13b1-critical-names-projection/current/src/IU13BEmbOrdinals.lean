import IU13BWExtract

/-! Internal ordinals cannot move down. Use Foundation in the given
model, including when its ordinal relation is externally ill-founded. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {X N j δ : M.obj}

theorem Elementary.map_ordinal (e : Elementary M X N j) (tn : M.isTrans N)
    (m : M.mem δ X) (o : M.Ordinal δ) : M.Ordinal (M.app j δ) := by
  have lift := tn _ (e.1.2 _ m).1
  refine ⟨e.map_trans tn m o.1,?_,?_⟩
  · have p := e.transfer3 (((((Emb.member M 1 0).and
      ((Emb.member M 2 1).and (Emb.member M 3 2))).imp
      (Emb.member M 3 1)).all 3 |>.all 2) |>.all 1) m m m
    have q : ∀ a, M.mem a N → ∀ b, M.mem b N → ∀ c, M.mem c N →
        M.mem a (M.app j δ) ∧ M.mem b a ∧ M.mem c b → M.mem c a :=
      p.mp (fun a _ b _ c _ h => o.2.1 _ h.1 _ h.2.1 _ h.2.2)
    intro a ha b hb c hc
    have ma := lift _ ha
    have mb := tn _ ma _ hb
    exact q _ ma _ mb _ (tn _ mb _ hc) ⟨ha,hb,hc⟩
  · have p := e.transfer3 ((((Emb.member M 1 0).and (Emb.member M 2 0)).imp
      ((Emb.equal M 1 2).or ((Emb.member M 1 2).or (Emb.member M 2 1)))).all 2 |>.all 1) m m m
    have q : ∀ a, M.mem a N → ∀ b, M.mem b N →
        M.mem a (M.app j δ) ∧ M.mem b (M.app j δ) → a = b ∨ M.mem a b ∨ M.mem b a :=
      p.mp (fun a _ b _ h => o.2.2 a b h.1 h.2)
    exact fun _ _ ha hb => q _ (lift _ ha) _ (lift _ hb) ⟨ha,hb⟩

theorem Elementary.ordinal_sub_image (e : Elementary M X N j) (tx : M.isTrans X)
    (tn : M.isTrans N) (m : M.mem δ X) (o : M.Ordinal δ) : M.sub δ (M.app j δ) := by
  obtain ⟨D,d⟩ := M.cut (M.succ δ) (M.env j)
    (fun s => ∃ y, M.atPair (s 1) (s 0) y ∧ ¬M.sub (s 0) y) (by int16410)
  change ∀ a, M.mem a D ↔ M.mem a (M.succ δ) ∧ ∃ y, M.atPair j a y ∧ ¬M.sub a y at d
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,ha,minimal⟩ := M.laws.foundation D (nonempty_set
    ((d _).mpr ⟨at_top _ _,_,(e.1.2 _ m).2,bad⟩))
  obtain ⟨le,y,edge,fail⟩ := (d a).mp ha
  rw [← map_at e.1 edge] at fail
  have ma : M.mem a X :=
    ((M.mem_succ _ _).mp le).elim (tx _ m _) (fun h => h.symm ▸ m)
  have oa := ordinal_le o le
  apply fail
  intro b ba
  have mb := tx _ ma _ ba
  have ih : M.sub b (M.app j b) := Classical.byContradiction fun no =>
    minimal _ ba ((d _).mpr ⟨below_top (below_le o le ba),_,(e.1.2 _ mb).2,no⟩)
  rcases ord_compare (ord_mem oa ba) (e.map_ordinal tn ma oa) with sub|ans
  · exact (not_self M _ (ih _ (sub _ ((e.mem_iff mb ma).mpr ba)))).elim
  · exact ans

end IU13B1.Large
