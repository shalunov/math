import ICSaturated
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

variable {κ D P T U W : V}
noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem scaleLift (fq : fn q (members C) (members Y))
    (lm : law z w (allY Y) m) (lt : lifted z w C Y q m M)
    {d : NN h} (pos : 0 < d) (pn : lawPortion z w Y d.val m n)
    (pD : lawPortion z w C d.val M D) : lifted z w C Y q n D := by
  apply (h.liftedIff fq pn.1 pD.1).mpr
  intro a A ay ia
  rw [((h.lawPortionIff lt.1 pos).mp pD).2 _ (invSub fq ia),
    ((h.lawPortionIff lm pos).mp pn).2 _ ay,(h.liftedIff fq lm lt.1).mp lt _ _ ay ia]

theorem dominateScheduled (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) (pk : prob z w (allY Y) Y κ)
    (family : fn f (N w) (fits z w C q κ)) :
    ∃ R, fits z w C q κ R ∧ ∀ a A, sub a Y → inverseImage q a A →
      ∀ i M, G f i M → mass h M A ≤ mass h R A := by
  obtain ⟨R,oR,sat⟩ := h.saturate ad cantor fq pk.1 (family.toRange (fun _ v => v.1))
  obtain ⟨r,⟨lr,rt⟩,_⟩ := h.pushExists fq oR.1
  have rr := (h.rep_iff_lifted ad cantor fq).mpr ⟨lr,R,rt⟩
  have eqR := (h.liftedIff fq lr oR.1).mp rt
  refine ⟨R,oR,?_⟩
  intro a A ay ia i M im
  have oM := (family.typed im).2
  obtain ⟨m,⟨lm,mt⟩,_⟩ := h.pushExists fq oM.1
  have eqM := (h.liftedIff fq lm oM.1).mp mt
  have rm := (h.rep_iff_lifted ad cantor fq).mpr ⟨lm,M,mt⟩
  have le := (h.massLe lm pk.1).mp ((h.allowedLift fq pk.1 lm mt).mp oM)
  rw [eqM _ _ ay ia,eqR _ _ ay ia]
  apply NN.squeeze
  intro d
  have pos := lt_of_le_of_lt d.nonneg d.nextGt
  obtain ⟨n,pn,_⟩ := h.lawPortionExists lm pos
  obtain ⟨D,pD,_⟩ := h.lawPortionExists oM.1 pos
  have nt := h.scaleLift fq lm mt pos pn pD
  have rn := h.repPortion ad cantor fq rm pos pn
  obtain ⟨s,rs,ss⟩ := h.sumRep ad cantor fq rr rn
  obtain ⟨P,hp⟩ := h.hahnExists ad cantor fq rs pk.1
  obtain ⟨B,ib⟩ := h.inverseExists fq (h.remove Y P)
  have nul := sat i M im d D pD _ _ (h.remSub Y P) ib (by
    intro b T bp bt
    have by' := bp.trans (h.remSub Y P)
    rw [eqR _ _ by' bt,(h.liftedIff fq pn.1 pD.1).mp nt _ _ by' bt,← ss _ by']
    exact (hp.2 _ _ _ (h.atMass rs.1 by') (h.atMass pk.1 by')).2
      (fun j jb jp => ((h.remDef _ _ _).mp (bp j jb)).2 jp))
  rw [eqM _ _ (h.remSub Y P) ib] at nul
  have na : mass h m (h.remove a P) = 0 := by
    apply le_antisymm _ (Mass.nn _)
    rw [← nul]
    apply h.massMono lm _ (h.remSub _ _)
    exact fun j t => (h.remDef _ _ _).mpr (((h.remDef _ _ _).mp t).imp_left (ay j))
  have ap := (h.meetLeft a P).trans ay
  have le' : mass h κ (h.meetSet a P) ≤ mass h s (h.meetSet a P) :=
    (hp.2 _ _ _ (h.atMass rs.1 ap) (h.atMass pk.1 ap)).1 (h.meetRight _ _)
  rw [← h.cutAlong lm ay P,na,add_zero]
  apply le_trans ((le _ ap).trans le')
  rw [ss _ ap]
  apply add_le_add (h.massMono lr (h.meetLeft _ _) ay)
  rw [((h.lawPortionIff lm pos).mp pn).2 _ ap,← Mass.divOne d pos]
  apply Mass.divMono
  rw [← h.massOne pk]
  exact (le _ ap).trans (h.massMono pk.1 ap (.refl _))
end ZF
end
end IU842
