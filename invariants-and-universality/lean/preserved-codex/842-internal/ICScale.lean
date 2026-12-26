import ICLawTools
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

def lawPortion (z w X d m n : V) := law z w (allY X) n ∧
  ∀ a r s, G m a r → G n a s → portion z w d r s
noncomputable section
namespace ZF
variable (h : ZF z w)
include h

omit h in
theorem invSub (fq : fn q (members C) (members Y)) (ib : inverseImage q a b) :
    sub b C := by
  intro i t
  obtain ⟨_,iu,_⟩ := (ib _).mp t
  exact (fq.typed iu).1

theorem liftedIff (fq : fn q (members C) (members Y)) (lm : law z w (allY Y) m)
    (lM : law z w (allY C) M) :
    lifted z w C Y q m M ↔
    ∀ a b, sub a Y → inverseImage q a b → mass h M b = mass h m a := by
  refine ⟨fun t a b ay ab => Mass.ext (h.valMass lM (t.2 _ _ _ ab (h.atMass lm ay))),?_⟩
  intro eq
  refine ⟨lM,?_⟩
  intro a b r ab ar
  rw [← h.valMass lm ar,← eq _ _ (lm.1.typed ar).1 ab]
  exact h.atMass lM (invSub fq ab)

theorem pushExists (fq : fn q (members C) (members Y)) (lM : law z w (allY C) M) :
    ∃! m, law z w (allY Y) m ∧ lifted z w C Y q m M := by
  obtain ⟨m,lm,pm⟩ := h.mapPart lM (.refl _) fq
  have lt : lifted z w C Y q m M := by
    refine ⟨lM,?_⟩
    intro a b r ab ar
    obtain ⟨_,c,ac,cr⟩ := (pm _ _).mp ar
    have eq : c = b := h.ext fun i => by
      have v := invSub fq ab i
      rw [ac,← ab]; tauto
    exact eq ▸ cr
  refine ⟨m,⟨lm,lt⟩,?_⟩
  rintro n ⟨ln,lv⟩
  apply h.lawEq ln lm
  intro a ay
  obtain ⟨b,ab⟩ := h.inverseExists fq a
  exact ((h.liftedIff fq ln lM).mp lv a b ay ab).symm.trans
    ((h.liftedIff fq lm lM).mp lt a b ay ab)

theorem lawPortionIff (lm : law z w (allY X) m) {d : NN h} (pos : 0 < d) :
    lawPortion z w X d.val m n ↔ law z w (allY X) n ∧
      ∀ a, sub a X → mass h n a = (mass h m a).divN pos := by
  refine ⟨fun t => ⟨t.1,fun a ax => Mass.ext (((mass h m a).portionIff pos).mp
    (t.2 _ _ _ (h.atMass lm ax) (h.atMass t.1 ax)))⟩,?_⟩
  rintro ⟨ln,v⟩
  refine ⟨ln,?_⟩
  intro a r s ar as'
  rw [← h.valMass lm ar,← h.valMass ln as',v _ (lm.1.typed ar).1]
  exact ((mass h m a).portionIff pos).mpr rfl

theorem lawPortionExists (lm : law z w (allY X) m) {d : NN h} (pos : 0 < d) :
    ∃! n, lawPortion z w X d.val m n := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨n,ln,pn⟩ := h.existsLaw X (fun a s => ∃ r, G m a r ∧ portion z w d.val r s)
    (by fm) (fun a => (mass h m a).divN pos) (by
      intro a ax s
      constructor
      · rintro ⟨r,ar,v⟩
        rw [← h.valMass lm ar] at v
        exact ((mass h m a).portionIff pos).mp v
      · rintro rfl
        exact ⟨_,h.atMass lm ax,((mass h m a).portionIff pos).mpr rfl⟩)
    (((mass h m z).divZeroIff pos).mpr (h.massZero lm)) (by
      intro a b c ax bx cx dj un
      rw [← Mass.divAdd,h.massSplit lm ax bx cx dj un]) (by
      intro f a ff ua gr ax r bd
      apply h.compareCuts ((mass h m a).divN pos).ok r.ok
      intro p t
      obtain ⟨u,hu,o⟩ := ((mass h m a).readDiv pos p).mp t
      obtain ⟨i,b,s,ib,bs,us⟩ := (lm.2.2.2 _ _ _ ff ua (h.atMass lm ax) gr _).mp hu
      rw [← h.valMass lm bs] at us
      exact G.liftSub (bd i b ib) (((mass h m b).readDiv pos p).mpr ⟨u,us,o⟩))
  refine ⟨n,(h.lawPortionIff lm pos).mpr ⟨ln,pn⟩,?_⟩
  intro u tu
  obtain ⟨lu,pu⟩ := (h.lawPortionIff lm pos).mp tu
  exact h.lawEq lu ln fun a ax => (pu a ax).trans (pn a ax).symm

theorem repPortion (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) (rm : rep z w C Y q m)
    {d : NN h} (pos : 0 < d) (p : lawPortion z w Y d.val m n) : rep z w C Y q n := by
  obtain ⟨lm,M,lM⟩ := (h.rep_iff_lifted ad cantor fq).mp rm
  obtain ⟨N',tn,_⟩ := h.lawPortionExists lM.1 pos
  obtain ⟨ln,pn⟩ := (h.lawPortionIff lm pos).mp p
  obtain ⟨lN,pN⟩ := (h.lawPortionIff lM.1 pos).mp tn
  refine (h.rep_iff_lifted ad cantor fq).mpr ⟨ln,N',(h.liftedIff fq ln lN).mpr ?_⟩
  intro a b ay ab
  rw [pN _ (invSub fq ab),pn a ay,(h.liftedIff fq lm lM.1).mp lM a b ay ab]

theorem parts (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) (rm : rep z w C Y q m) :
    ∃ f, fn f (N w) (rep z w C Y q) ∧
      ∀ (i : NN h) n, G f i.val n → lawPortion z w Y i.next.val m n := by
  have : Nonempty V := ⟨z⟩
  have pos (i : NN h) : 0 < i.next := lt_of_le_of_lt i.nonneg i.nextGt
  obtain ⟨f,ff,pf⟩ := h.assign w (fun i n => ∃ j, succ i j ∧ lawPortion z w Y j m n)
    (by fm) (rep z w C Y q) (by
      intro i ni
      let a : NN h := ⟨i,ni⟩
      obtain ⟨n,pn,u⟩ := h.lawPortionExists rm.1 (pos a)
      refine ⟨n,⟨_,a.step,pn⟩,?_⟩
      rintro r ⟨j,ij,p⟩
      rw [h.uniqueSucc ij a.step] at p
      exact u _ p) (by
      rintro i n ni ⟨j,ij,p⟩
      let a : NN h := ⟨i,ni⟩
      rw [h.uniqueSucc ij a.step] at p
      exact h.repPortion ad cantor fq rm (pos a) p)
  refine ⟨f,ff,?_⟩
  intro i n t
  obtain ⟨_,j,sj,p⟩ := (pf _ _).mp t
  rw [h.uniqueSucc sj i.step] at p
  exact p
end ZF
end
end IU842
