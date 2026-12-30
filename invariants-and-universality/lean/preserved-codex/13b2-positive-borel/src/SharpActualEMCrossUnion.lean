import SharpActualEMCrossLength
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {P R H C U W S T B : V.obj}

/-- Quantifying over the two graphs permits a single internal test for
all relations between R and P, including the relation chosen at the
last exceptional slot. -/
private def crossUnionGraph (V : ZFCModel.{0}) (o C U W S T L B n : V.obj) : Prop :=
  ∀ a b, V.Map a o U → V.Map b o W →
    (∀ h x y, V.mem h o → V.atPair a h x → V.atPair b h y →
      V.atPair L x y ∨ V.mem h n ∧ V.atPair B x y) →
    ∀ c, V.mem c C → (V.atPair S c a ↔ V.atPair T c b)

private theorem crossUnionRead {L n : V.obj} :
    crossUnionGraph V V.omega C U W S T L B n ↔ sharpEMCrossAt V C U W S T L B n := by
  constructor
  · intro all a b am bm row
    refine all a b am bm ?_
    intro h x y hw hx hy
    rw [← map_at am hx,← map_at bm hy]
    exact row h hw
  · intro all a b am bm row
    exact all a b am bm (fun h hw => row h _ _ hw (am.2 _ hw).2 (bm.2 _ hw).2)

private theorem crossUnionBase {L : V.obj} :
    crossUnionGraph V V.omega C U W S T L B V.empty ↔ sharpEMCross V C U W S T L := by
  rw [crossUnionRead]
  exact ⟨fun good a b am bm row => good _ _ am bm (fun h hw => .inl (row h hw)),
    fun good a b am bm row => good _ _ am bm (fun h hw =>
      (row h hw).resolve_right (fun q => V.laws.empty_spec _ q.1))⟩

private def crossUnionAt (V : ZFCModel.{0}) (P R C U W S T B n : V.obj) :=
  ∀ L, V.sub L P → V.sub R L → sharpEMCross V C U W S T L →
    sharpEMCrossAt V C U W S T L B n

private theorem crossUnionSet (V : ZFCModel.{0}) (P R C U W S T B : V.obj) :
    ∃ D, ∀ m, V.mem m D ↔ V.mem m V.omega ∧ ¬ crossUnionAt V P R C U W S T B m := by
  obtain ⟨D,cut⟩ := V.cut V.omega
    (push C (push U (push W (push S (push T (push R (push B (push V.omega
      (push P (V.env V.empty))))))))))
    (fun s => ¬ ∀ L, V.sub L (s 9) → V.sub (s 6) L →
      crossUnionGraph V (s 8) (s 1) (s 2) (s 3) (s 4) (s 5) L (s 7) (s 10) →
      crossUnionGraph V (s 8) (s 1) (s 2) (s 3) (s 4) (s 5) L (s 7) (s 0))
    (by
      unfold crossUnionGraph
      repeat first | apply D.graph | apply D.sub | apply D.atom | apply D.atPair | apply D.both
                   | apply D.either | apply D.iff | apply D.neg | apply D.imp | apply D.every)
  refine ⟨D,fun m => (cut m).trans (and_congr Iff.rfl (not_congr ?_))⟩
  exact forall_congr' fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr crossUnionBase crossUnionRead

/-- Add the diagonal pair at the last exceptional position, leaving
every previously available pair in place. -/
private theorem crossUnionInsert {L x : V.obj} (prod : V.Product U W P)
    (lp : V.sub L P) (xu : V.mem x U) (xw : V.mem x W) :
    ∃ M, V.sub M P ∧ V.sub L M ∧ V.atPair M x x ∧
      ∀ i j, V.mem i U → V.mem j W →
        (V.atPair M i j ↔ V.atPair L i j ∨ i = x ∧ j = x) := by
  obtain ⟨M,rel⟩ := V.relate U W (push L (V.env x))
    (fun s => V.atPair (s 2) (s 0) (s 1) ∨ s 0 = s 3 ∧ s 1 = s 3) (by int16410)
  change V.Rel U W M (fun i j => V.atPair L i j ∨ i = x ∧ j = x) at rel
  refine ⟨M,fun z zm => (prod z).mpr (rel.1 _ zm),?_,
    (rel.2 _ _ xu xw).mpr (.inr ⟨rfl,rfl⟩),rel.2⟩
  intro z zl
  obtain ⟨i,j,iu,jw,rfl⟩ := (prod z).mp (lp _ zl)
  exact (rel.2 _ _ iu jw).mpr (.inl zl)

/-- A diagonal set of stable entries may be used at all positions of
an internally finite prefix. The induction ranges simultaneously over
all good L so that the predecessor can use one new diagonal pair. -/
theorem sharp_actual_em_cross_union (prod : V.Product U W P)
    (base : sharpEMCross V C U W S T R) (rp : V.sub R P)
    (stable : ∀ x, V.mem x H → V.mem x U ∧ V.mem x W ∧
      ∀ L M, V.sub L P → V.sub R L → sharpEMCross V C U W S T L → V.sub M P →
        (∀ i j, V.mem i U → V.mem j W → (V.atPair M i j ↔ V.atPair L i j ∨ i = x ∧ j = x)) →
          sharpEMCross V C U W S T M)
    (diag : V.Rel U W B (fun x y => x = y ∧ V.mem x H)) :
    ∀ n, V.mem n V.omega → sharpEMCrossAt V C U W S T R B n := by
  obtain ⟨D,read⟩ := crossUnionSet V P R C U W S T B
  intro n nw
  suffices crossUnionAt V P R C U W S T B n from this R rp (fun _ h => h) base
  apply Classical.byContradiction
  intro bad
  obtain ⟨m,md,least⟩ := V.laws.foundation D (nonempty_set ((read _).mpr ⟨nw,bad⟩))
  obtain ⟨mw,fail⟩ := (read m).mp md
  apply fail
  rcases V.pred m mw with rfl|⟨k,kw,rfl⟩
  · intro L _ _ good a b am bm row
    exact good _ _ am bm (fun h hw =>
      (row h hw).resolve_right (fun q => V.laws.empty_spec _ q.1))
  · have prev : crossUnionAt V P R C U W S T B k :=
      Classical.byContradiction fun no =>
        least k ((V.mem_succ _ _).mpr (.inr rfl)) ((read k).mpr ⟨kw,no⟩)
    intro L lp rl good a b am bm row
    have ext : ∃ M, V.sub M P ∧ V.sub L M ∧ sharpEMCross V C U W S T M ∧
        V.atPair M (V.app a k) (V.app b k) := by
      rcases row k kw with old|⟨_,fresh⟩
      · exact ⟨L,lp,fun _ h => h,good,old⟩
      obtain ⟨eq,hit⟩ := (diag.2 _ _ (am.2 _ kw).1 (bm.2 _ kw).1).mp fresh
      obtain ⟨xu,xw,add⟩ := stable _ hit
      obtain ⟨M,mp,lm,xx,test⟩ := crossUnionInsert prod lp xu xw
      exact ⟨M,mp,lm,add _ _ lp rl good mp test,by rw [← eq]; exact xx⟩
    obtain ⟨M,mp,lm,ok,pair⟩ := ext
    refine prev M mp (fun _ h => lm _ (rl _ h)) ok a b am bm ?_
    intro h hw
    rcases row h hw with old|⟨hk,new⟩
    · exact .inl (lm _ old)
    rcases (V.mem_succ _ _).mp hk with hk|rfl
    · exact .inr ⟨hk,new⟩
    · exact .inl pair

end IU13B2.Dyadic.InternalTree.Loom
