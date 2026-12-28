import SharpMarkedCollapseHull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 38000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpRosterEdges (V : ZFCModel.{0}) (A E G : V.obj) : Prop :=
  (∀ i j, V.atPair E i j → V.mem i A ∧ V.mem j A) ∧
  ∀ i j, V.mem i A → V.mem j A →
    (V.atPair E i j ↔ V.mem (V.app G i) (V.app G j))

def sharpCollapseEquation (V : ZFCModel.{0}) (D E F U : V.obj) : Prop :=
  V.Map F D U ∧ ∀ i y, V.atPair F i y → ∀ z, V.mem z y ↔
    ∃ j, V.atPair E j i ∧ V.atPair F j z

def sharpBCollapseEquation (D E F U : Nat) : SharpBoundedFormula :=
  (sharpBMap F D U).and
    (.allMem D (.allMem (U+1) (.imp (sharpBAtPair (F+2) 1 0)
      ((SharpBoundedFormula.allMem 0 (.someMem (D+3)
        ((sharpBAtPair (E+4) 0 3).and (sharpBAtPair (F+4) 0 1)))).and
        (.allMem (D+2) (.allMem (U+3) (.imp (sharpBAtPair (E+4) 1 3)
          (.imp (sharpBAtPair (F+4) 1 0) (.mem 0 2)))))))))

theorem sharp_bcollapse_equation_sat (s : Nat → V.obj) (D E F U : Nat) :
    (sharpBCollapseEquation D E F U).sat V s ↔ sharpCollapseEquation V (s D) (s E) (s F) (s U) := by
  unfold sharpBCollapseEquation sharpCollapseEquation
  simp only [SharpBoundedFormula.sat_and,sharp_bmap_sat]
  apply and_congr_right
  intro m
  simp only [SharpBoundedFormula.sat,SharpBoundedFormula.sat_and,SharpBoundedFormula.sat_someMem,
    sharp_bat_pair_sat,push]
  constructor
  · intro h i y iy z
    obtain ⟨id,yu⟩ := pair_domain m iy
    obtain ⟨p,q⟩ := h _ id _ yu iy
    exact ⟨fun zy => (p _ zy).imp (fun _ h => h.2),
      fun ⟨j,ji,jz⟩ => q _ (pair_domain m jz).1 _ (pair_domain m jz).2 ji jz⟩
  · intro h i _ y _ iy
    refine ⟨fun z zy => ?_,fun j _ z _ ji jz => (h _ _ iy _).mpr ⟨j,ji,jz⟩⟩
    obtain ⟨j,ji,jz⟩ := (h _ _ iy _).mp zy
    exact ⟨j,(pair_domain m jz).1,ji,jz⟩

theorem sharp_restrict_actual_roster {A E G T D : V.obj}
    (gm : V.Map G A T) (onto : V.Onto G A T) (trans : V.isTrans T)
    (edges : sharpRosterEdges V A E G) (down : sharpDownward V A E D) :
    ∃ F, sharpCollapseEquation V D E F T ∧ sharpAssignmentAgree V D G F := by
  obtain ⟨F,fm,ag⟩ := sharp_restrict_assignment gm down.1
  have reads (i : V.obj) (id : V.mem i D) : V.atPair F i (V.app G i) :=
    (ag _ _ id).mp (gm.2 _ (down.1 _ id)).2
  refine ⟨F,⟨fm,?_⟩,ag⟩
  intro i y iy z
  have id := (pair_domain fm iy).1
  have yT := (pair_domain fm iy).2
  have iy' := (ag _ _ id).mpr iy
  have eq := map_at gm iy'
  constructor
  · intro zy
    obtain ⟨j,ja,jz⟩ := onto _ (trans _ yT _ zy)
    have ji := (edges.2 _ _ ja (down.1 _ id)).mpr (jz.symm ▸ (eq.symm ▸ zy))
    have jd := down.2 _ id _ ja ji
    exact ⟨j,ji,jz ▸ reads _ jd⟩
  · rintro ⟨j,ji,jz⟩
    have jd := (pair_domain fm jz).1
    have fz := map_at gm ((ag _ _ jd).mpr jz)
    exact fz ▸ eq ▸ (edges.2 _ _ (down.1 _ jd) (down.1 _ id)).mp ji

theorem sharp_collapse_roster_unique {A E G T D F U : V.obj}
    (gm : V.Map G A T) (onto : V.Onto G A T) (trans : V.isTrans T)
    (edges : sharpRosterEdges V A E G) (down : sharpDownward V A E D)
    (code : sharpCollapseEquation V D E F U) :
    sharpAssignmentAgree V D G F := by
  obtain ⟨H,hr,hg⟩ := sharp_restrict_actual_roster gm onto trans edges down
  obtain ⟨hm,he⟩ := hr
  obtain ⟨fm,fe⟩ := code
  let mismatch (x : V.obj) := ∃ i y, V.atPair H i x ∧ V.atPair F i y ∧ x ≠ y
  obtain ⟨Bad,rB⟩ := V.cut T (push H (V.env F))
    (fun s => ∃ i y, V.atPair (s 1) i (s 0) ∧ V.atPair (s 2) i y ∧ s 0 ≠ y)
    (by
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      exact (ZFCModel.D.atPair V 3 1 2).both ((ZFCModel.D.atPair V 4 1 0).both
        ((ZFCModel.D.equal V 2 0).neg)))
  change ∀ x, V.mem x Bad ↔ V.mem x T ∧ mismatch x at rB
  have agree (i : V.obj) (id : V.mem i D) : V.app H i = V.app F i := by
    by_contra no
    have bad := (rB _).mpr ⟨(hm.2 _ id).1,i,_,(hm.2 _ id).2,(fm.2 _ id).2,no⟩
    obtain ⟨x,xB,least⟩ := V.laws.foundation Bad (nonempty_set bad)
    obtain ⟨xT,j,y,jx,jy,ne⟩ := (rB _).mp xB
    have predecessor (k a b : V.obj) (kj : V.atPair E k j)
        (ka : V.atPair H k a) (kb : V.atPair F k b) : a = b := by
      have ax := (he _ _ jx _).mpr ⟨k,kj,ka⟩
      exact Classical.byContradiction fun no => least _ ax
        ((rB _).mpr ⟨(pair_domain hm ka).2,k,b,ka,kb,no⟩)
    apply ne
    apply V.laws.ext
    intro z
    constructor
    · intro hz
      obtain ⟨k,kj,kz⟩ := (he _ _ jx _).mp hz
      have kb := (fm.2 _ (pair_domain hm kz).1).2
      have eq := predecessor _ _ _ kj kz kb
      exact eq.symm ▸ (fe _ _ jy _).mpr ⟨k,kj,kb⟩
    · intro hz
      obtain ⟨k,kj,kz⟩ := (fe _ _ jy _).mp hz
      have ka := (hm.2 _ (pair_domain fm kz).1).2
      have eq := predecessor _ _ _ kj ka kz
      exact eq ▸ (he _ _ jx _).mpr ⟨k,kj,ka⟩
  intro i y id
  refine (hg _ _ id).trans ?_
  exact ⟨fun h => ((agree _ id).symm.trans (map_at hm h)) ▸ (fm.2 _ id).2,
    fun h => ((agree _ id).trans (map_at fm h)) ▸ (hm.2 _ id).2⟩

theorem sharp_collapse_range_change {D E F U : V.obj} (h : sharpCollapseEquation V D E F U) :
    sharpCollapseEquation V D E F (V.sUnion (V.sUnion F)) := by
  have yRange (i y : V.obj) (e : V.atPair F i y) : V.mem y (V.sUnion (V.sUnion F)) := by
    have yn : V.mem y (V.pair i y) := (V.laws.pair_spec _ _ _).mpr (.inr rfl)
    have mid : V.mem (V.pair i y) (V.sUnion F) := (V.laws.union_spec _ _).mpr
      ⟨V.ordered i y,e,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
    exact (V.laws.union_spec _ _).mpr ⟨_,mid,yn⟩
  exact ⟨⟨h.1.1,fun i ir => ⟨yRange _ _ (h.1.2 _ ir).2,(h.1.2 _ ir).2⟩⟩,h.2⟩

end IU13B2.Dyadic.InternalTree.Loom
