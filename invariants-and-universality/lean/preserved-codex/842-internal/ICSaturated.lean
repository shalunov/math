import ICDensity
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

variable {κ D P T U W : V}
noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem takeAll (fq : fn q (members C) (members Y)) (pk : law z w (allY Y) κ)
    (ok : fits z w C q κ L) (lM : law z w (allY C) M)
    (inc : increase z w C Y q κ L M R) (ay : sub a Y) (ia : inverseImage q a A)
    (bd : ∀ b B, sub b a → inverseImage q b B → mass h L B + mass h M B ≤ mass h κ b) :
    mass h L C + mass h M A ≤ mass h R C := by
  obtain ⟨n,ln,s⟩ := h.sliceExists ok.1 lM (invSub fq ia)
  have v := (h.sliceAllowedIff fq pk ok lM ln s ia ay).mpr bd
  have le := h.increaseGe inc ⟨v,a,A,ay,ia,s⟩ (.refl _)
  rwa [(h.sliceIff ok.1 lM ln).mp s _ (.refl _),h.meetFull (invSub fq ia)] at le

theorem maximalDensity (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) (pk : law z w (allY Y) κ)
    (ok : fits z w C q κ L) (lM : law z w (allY C) M) (inc : increase z w C Y q κ L M R) :
    ∃ p P, sub p Y ∧ inverseImage q p P ∧
      (∀ b, sub b C → mass h R b = mass h L b + mass h M (h.meetSet b P)) ∧
      ∀ a A, sub a Y → inverseImage q a A →
        (∀ b B, sub b a → inverseImage q b B → mass h L B + mass h M B ≤ mass h κ b) →
        mass h M A ≤ mass h M P := by
  obtain ⟨p,P,py,ip,density⟩ := h.simpleDensity ad cantor fq ok lM inc
  refine ⟨p,P,py,ip,density,?_⟩
  intro a A ay ia bd
  have le := h.takeAll fq pk ok lM inc ay ia bd
  rw [density _ (.refl _),h.meetFull (invSub fq ip)] at le
  exact le_of_add_le_add_left le

theorem saturate (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) (pk : law z w (allY Y) κ)
    (family : fn f (N w) (law z w (allY C))) :
    ∃ R, fits z w C q κ R ∧
      ∀ i M, G f i M → ∀ (d : NN h) D, lawPortion z w C d.next.val M D →
      ∀ a A, sub a Y → inverseImage q a A →
      (∀ b B, sub b a → inverseImage q b B → mass h R B + mass h D B ≤ mass h κ b) →
      mass h M A = 0 := by
  obtain ⟨g,fg,sched⟩ := h.schedule family
  obtain ⟨F,hF,pF⟩ := h.buildIncreases fq pk fg
  have mono : ∀ i j m n, G F i m → G F j n → sub i j → leM m n :=
    fun _ _ _ _ im jn ij => h.increasesMono fg hF pF im jn ij
  obtain ⟨R,oR,above,nogap⟩ := h.increasingSup fq pk hF mono
  refine ⟨R,oR,?_⟩
  intro i M im d D pd a A ay ia bd
  have pos := lt_of_le_of_lt d.nonneg d.nextGt
  have lm := (family.typed im).2
  obtain ⟨ld,scale⟩ := (h.lawPortionIff lm pos).mp pd
  rw [← Mass.divZeroIff (mass h M A) pos,← scale A (invSub fq ia)]
  apply nogap
  intro t L tl
  obtain ⟨s,m,ts,sm,pm⟩ := sched i M im d t (hF.typed tl).1
  have eq : m = D := (h.lawPortionExists lm pos).unique pm pd
  subst m
  have ns := (fg.typed sm).1
  obtain ⟨p,sp⟩ := hF.val ns
  obtain ⟨j,nj,sj⟩ := h.next ns
  obtain ⟨n,jn⟩ := hF.val nj
  have op' := (hF.typed sp).2
  have bd' : ∀ b B, sub b a → inverseImage q b B →
      mass h p B + mass h D B ≤ mass h κ b := by
    intro b B ba ib
    exact (add_le_add ((h.massLe op'.1 oR.1).mp (above s p sp) B (invSub fq ib)) le_rfl).trans
      (bd b B ba ib)
  obtain ⟨_,P,_,ip,density,maximal⟩ :=
    h.maximalDensity ad cantor fq pk op' ld (pF s j p n D sj sp jn sm)
  have le : mass h p C + mass h D A ≤ mass h n C := by
    rw [density _ (.refl _),h.meetFull (invSub fq ip)]
    exact add_le_add le_rfl (maximal a A ay ia bd')
  have v := (h.massLe (hF.typed tl).2.1 op'.1).mp (mono t s L p tl sp ts) C (.refl _)
  exact (add_le_add v le_rfl).trans (le.trans ((h.massLe (hF.typed jn).2.1 oR.1).mp
    (above j n jn) C (.refl _)))
end ZF
end
end IU842
