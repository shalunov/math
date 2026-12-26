import ICSelection
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

variable {κ D P T U W : V}
noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem representedMaximum (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y))
    (rm : rep z w C Y q m) (rn : rep z w C Y q n) :
    ∃ R, rep z w C Y q R ∧ leM m R ∧ leM n R ∧
      ∀ κ, law z w (allY Y) κ → leM m κ → leM n κ → leM R κ := by
  obtain ⟨P,hp⟩ := h.hahnExists ad cantor fq rm rn.1
  obtain ⟨u,ru,pu⟩ := h.restrictRep ad cantor fq rm hp.1
  obtain ⟨v,rv,pv⟩ := h.restrictRep ad cantor fq rn (h.remSub Y P)
  obtain ⟨R,rR,pR⟩ := h.sumRep ad cantor fq ru rv
  have eq (a : V) (ay : sub a Y) :
      mass h R a = mass h m (h.meetSet a P) + mass h n (h.remove a P) := by
    have e : h.meetSet a (h.remove Y P) = h.remove a P := by
      apply h.ext
      intro i
      have u := ay i
      rw [h.meetDef,h.remDef,h.remDef]
      tauto
    rw [pR _ ay,pu _ ay,pv _ ay,e]
  refine ⟨R,rR,(h.massLe rm.1 rR.1).mpr ?_,(h.massLe rn.1 rR.1).mpr ?_,?_⟩
  · intro a ay
    have by' := (h.remSub a P).trans ay
    rw [eq _ ay,← h.cutAlong rm.1 ay P]
    apply add_le_add le_rfl
    exact (hp.2 _ _ _ (h.atMass rm.1 by') (h.atMass rn.1 by')).2
      (fun i ib ip => ((h.remDef _ _ _).mp ib).2 ip)
  · intro a ay
    have by' := (h.meetLeft a P).trans ay
    rw [eq _ ay,← h.cutAlong rn.1 ay P]
    apply add_le_add _ le_rfl
    exact (hp.2 _ _ _ (h.atMass rm.1 by') (h.atMass rn.1 by')).1 (h.meetRight _ _)
  · intro κ lk mk nk
    apply (h.massLe rR.1 lk).mpr
    intro a ay
    rw [eq _ ay,← h.cutAlong lk ay P]
    exact add_le_add ((h.massLe rm.1 lk).mp mk _ ((h.meetLeft _ _).trans ay))
      ((h.massLe rn.1 lk).mp nk _ ((h.remSub _ _).trans ay))

theorem greatestRepresented (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) (pk : prob z w (allY Y) Y κ) :
    ∃ R, rep z w C Y q R ∧ leM R κ ∧ ∀ m, rep z w C Y q m → leM m κ → leM m R := by
  obtain ⟨R,rR,rk,best⟩ := h.largestMass ad cantor fq pk
  refine ⟨R,rR,rk,?_⟩
  intro m rm mk
  obtain ⟨p,rp,mp,up,least⟩ := h.representedMaximum ad cantor fq rm rR
  have bd := best p rp (least κ pk.1 mk rk)
  apply (h.massLe rm.1 rR.1).mpr
  intro a ay
  apply le_trans ((h.massLe rm.1 rp.1).mp mp a ay)
  have le := (h.massLe rR.1 rp.1).mp up _ (h.remSub Y a)
  rw [← h.massComplement rp.1 ay,← h.massComplement rR.1 ay] at bd
  exact le_of_add_le_add_right ((add_le_add le_rfl le).trans bd)
end ZF
end
end IU842
