import IU845Scale
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}
variable {i j k l m n f g p q u v t r s A B C D' H F R J K X T U Y : V}
noncomputable section
set_option maxRecDepth 7500
set_option maxHeartbeats 5000000


def up845 (z w m F n : V) :=
  ∀ A x y t u, G n A x → G m A y → cut z w t → times845 z w y t u →
    (∀ i r, e i A → G F i r → sub r t) → sub x u

def down845 (z w m F n : V) :=
  ∀ A x y t u, G n A x → G m A y → cut z w t → times845 z w y t u →
    (∀ i r, e i A → G F i r → sub t r) → sub u x

def weighted845 (z w C m F n : V) :=
  law z w (allY C) n ∧ up845 z w m F n ∧ down845 z w m F n

def unit845 (h : ZF z w) (C F : V) :=
  fn F (members C) (cut z w) ∧ ∀ x, e x C → mass h F x ≤ 1

namespace ZF
variable (h : ZF z w)
include h

theorem upEq845 (lm : law z w (allY C) m) (ff : fn F (members C) (cut z w))
    (ln : law z w (allY C) n) : up845 z w m F n ↔
    ∀ A, sub A C → ∀ t : Mass h, (∀ x, e x A → mass h F x ≤ t) →
      mass h n A ≤ mass h m A * t := by
  constructor
  · intro u A ac t bd
    refine u _ _ _ _ _ (h.atMass ln ac) (h.atMass lm ac) t.ok
      ((Mass.timesIff _ _).mpr rfl) ?_
    intro x v xa xv
    rw [ff.unique xv (h.point845 ff (ac _ xa)) (ac _ xa)]
    exact bd _ xa
  intro u A x y t r ax ay ct p bd
  have ac := (ln.1.typed ax).1
  rw [← h.valMass lm ay] at p
  rw [← h.valMass ln ax,(Mass.timesIff _ ⟨t,ct⟩).mp p]
  exact u _ ac ⟨t,ct⟩ fun i ia => bd _ _ ia (h.point845 ff (ac _ ia))

theorem downEq845 (lm : law z w (allY C) m) (ff : fn F (members C) (cut z w))
    (ln : law z w (allY C) n) : down845 z w m F n ↔
    ∀ A, sub A C → ∀ t : Mass h, (∀ x, e x A → t ≤ mass h F x) →
      mass h m A * t ≤ mass h n A := by
  constructor
  · intro u A ac t bd
    refine u _ _ _ _ _ (h.atMass ln ac) (h.atMass lm ac) t.ok
      ((Mass.timesIff _ _).mpr rfl) ?_
    intro x v xa xv
    rw [ff.unique xv (h.point845 ff (ac _ xa)) (ac _ xa)]
    exact bd _ xa
  intro u A x y t r ax ay ct p bd
  have ac := (ln.1.typed ax).1
  rw [← h.valMass lm ay] at p
  rw [← h.valMass ln ax,(Mass.timesIff _ ⟨t,ct⟩).mp p]
  exact u _ ac ⟨t,ct⟩ fun i ia => bd _ _ ia (h.point845 ff (ac _ ia))

theorem weight845 (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (allY C) m) (ff : unit845 h C F) : ∃ n, weighted845 z w C m F n := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨D,d⟩ := h.namedLaws C
  obtain ⟨B,b⟩ := h.sep D (up845 z w m F) (by fm)
  have lb (p : V) (pb : e p B) := (d p).mp ((b _).mp pb).1
  have ub (p : V) (pb : e p B) := (h.upEq845 lm ff.1 (lb _ pb)).mp ((b _).mp pb).2
  have non : ∃ p, e p B := by
    obtain ⟨p,lp,hp⟩ := h.nullLaw C
    refine ⟨p,(b p).mpr ⟨(d _).mpr lp,(h.upEq845 lm ff.1 lp).mpr ?_⟩⟩
    intro A ac t _
    rw [hp A ac]
    exact Mass.nn _
  have dir (p q : V) (pb : e p B) (qb : e q B) : ∃ r, e r B ∧ leM p r ∧ leM q r := by
    obtain ⟨r,A,lr,pr,qr,eq⟩ := h.glue845 ad cantor (lb _ pb) (lb _ qb)
    refine ⟨r,(b _).mpr ⟨(d _).mpr lr,(h.upEq845 lm ff.1 lr).mpr ?_⟩,pr,qr⟩
    intro a ac t bd
    rw [eq a ac,← h.cutAlong lm ac A,Mass.prodAdd]
    exact add_le_add (ub _ pb _ ((h.meetLeft _ _).trans ac) t fun x hx => bd x (h.meetLeft _ _ _ hx))
      (ub _ qb _ ((h.remSub _ _).trans ac) t fun x hx => bd x (h.remSub _ _ _ hx))
  obtain ⟨n,ln,sn⟩ := h.supLaws lb (mass h m C) (fun p pb => by
    simpa only [Mass.prodOne] using ub p pb C (sub.refl _) 1 ff.2) non dir
  refine ⟨n,ln,(h.upEq845 lm ff.1 ln).mpr ?_,(h.downEq845 lm ff.1 ln).mpr ?_⟩
  · intro A ac t bd
    exact h.supLe lb _ _ (sn _ _ (h.atMass ln ac)) fun p pb => ub p pb A ac t bd
  intro A ac t bd
  obtain ⟨q,lq,pq⟩ := h.restrictLaw lm ac
  obtain ⟨p,lp,pp⟩ := h.scale845 lq t
  have pb : e p B := by
    refine (b _).mpr ⟨(d _).mpr lp,(h.upEq845 lm ff.1 lp).mpr ?_⟩
    intro a ca r br
    rw [pp a ca,pq a ca]
    by_cases ex : ∃ x, e x (h.meetSet a A)
    · obtain ⟨x,hx⟩ := ex
      obtain ⟨xa,xA⟩ := (h.meetDef _ _ _).mp hx
      exact Mass.prodLe (h.massMono lm (h.meetLeft _ _) ca) ((bd x xA).trans (br x xa))
    have nil : h.meetSet a A = z :=
      h.ext fun x => ⟨fun hx => (ex ⟨x,hx⟩).elim,fun hx => (h.empty x hx).elim⟩
    rw [nil,h.massZero lm,Mass.prodComm,Mass.prodZero]
    exact Mass.nn _
  have le := h.leSup lp pb ac _ (sn _ _ (h.atMass ln ac))
  rw [pp A ac,pq A ac,h.meetFull (sub.refl _)] at le
  exact le

end ZF
end
end IU842
