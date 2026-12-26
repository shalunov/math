import ICRestrict
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

noncomputable section
namespace ZF
variable (h : ZF z w)
include h

omit h in
theorem invFull (fq : fn q (members C) (members Y)) : inverseImage q Y C := by
  intro x
  constructor
  · intro xc
    obtain ⟨y,xy⟩ := fq.val xc
    exact ⟨y,xy,(fq.typed xy).2⟩
  · rintro ⟨_,xy,_⟩
    exact (fq.typed xy).1

theorem singularSide (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) (rm : rep z w C Y q m)
    (lt : law z w (allY Y) t)
    (sing : ∀ v, rep z w C Y q v → leM v t → G v Y z)
    (ha : hahn Y m t a) : mass h m (h.remove Y a) = 0 := by
  obtain ⟨n,rn,pn⟩ := h.restrictRep ad cantor fq rm (h.remSub Y a)
  have le : leM n t := by
    apply (h.massLe rn.1 lt).mpr
    intro b bY
    rw [pn b bY]
    have by' := (h.meetLeft b (h.remove Y a)).trans bY
    have dj : disjoint a (h.meetSet b (h.remove Y a)) :=
      fun i u v => ((h.remDef _ _ i).mp (h.meetRight _ _ i u)).2 v
    exact le_trans (show mass h m _ ≤ mass h t _ from
      (ha.2 _ _ _ (h.atMass rm.1 by') (h.atMass lt by')).2 dj)
      (h.massMono lt (h.meetLeft _ _) bY)
  have eq : mass h n Y = 0 := Mass.ext (h.valMass rn.1 (sing n rn le))
  rwa [pn _ (.refl _),h.meetFull (h.remSub Y a)] at eq

theorem singularSeparation (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) (rm : rep z w C Y q m)
    (unit : mass h m Y = 1) (lt : law z w (allY Y) t)
    (sing : ∀ v, rep z w C Y q v → leM v t → G v Y z) :
    ∃ A, sub A Y ∧ mass h m A = 1 ∧ mass h t A = 0 := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨f,ff,pf⟩ := h.parts ad cantor fq rm
  obtain ⟨g,fg,pg⟩ := h.assign w (fun _ x => x = t) (by fm) (law z w (allY Y))
    (fun _ _ => ⟨t,rfl,fun _ u => u⟩) (fun _ _ _ u => u.symm ▸ lt)
  obtain ⟨P,fp,pp⟩ := h.hahnSequence ad cantor fq ff fg
  have good (i : NN h) (a : V) (ia : G P i.val a) :
      mass h m (h.remove Y a) = 0 ∧ mass h t a ≤ i.fee := by
    obtain ⟨n,in'⟩ := ff.val i.nat
    have ha := pp _ _ _ _ ia in' ((pg _ _).mpr ⟨i.nat,rfl⟩)
    have rn := (ff.typed in').2
    have pos : 0 < i.next := lt_of_le_of_lt i.nonneg i.nextGt
    obtain ⟨ln,pn⟩ := (h.lawPortionIff rm.1 pos).mp (pf _ _ in')
    have neg := h.singularSide ad cantor fq rn lt sing ha
    rw [pn _ (h.remSub Y a),Mass.divZeroIff] at neg
    have le : mass h t a ≤ mass h n a :=
      (ha.2 _ _ _ (h.atMass ln ha.1) (h.atMass lt ha.1)).1 (.refl _)
    have bd := le.trans (h.massMono ln ha.1 (.refl _))
    rw [pn _ (.refl _),unit,Mass.divOne] at bd
    exact ⟨neg,bd⟩
  have F := h.fullField Y
  obtain ⟨v,fv,pv⟩ := h.complements F fp
  obtain ⟨B,by',ub⟩ := F.unions v fv
  have bz := h.zeroUnion rm.1 fv ub by' (by
    intro i b ib
    have ni := (fv.typed ib).1
    obtain ⟨a,ia⟩ := fp.val ni
    rw [← h.remEq (pv _ _ _ ni ia ib)]
    exact (good ⟨i,ni⟩ a ia).1)
  have full := h.massComplement rm.1 by'
  rw [bz,zero_add,unit] at full
  have cap := h.complementUnion F fp fv pv ub (h.remDef Y B)
  refine ⟨_,h.remSub Y B,full,le_antisymm (NN.squeeze ?_) (Mass.nn _)⟩
  intro i
  obtain ⟨a,ia⟩ := fp.val i.nat
  rw [zero_add]
  exact (h.massMono lt (fun x u => (cap x).mp u _ _ i.nat ia)
    (fp.typed ia).2).trans (good _ a ia).2
end ZF
end
end IU842
