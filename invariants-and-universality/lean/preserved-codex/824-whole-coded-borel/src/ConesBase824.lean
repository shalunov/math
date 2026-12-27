import AlgJoin824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Degree
open Relative Run
universe u
variable {M N : Sets.{u}} (h : ZF M) (j : Inner M N)
variable {p q r b : M.obj}

def cofinalReal (M : Sets.{u}) (P : M.obj → Prop) :=
  ∀ b, real M b → ∃ x, real M x ∧ tle M b x ∧ P x

theorem cofinal_iff {P : M.obj → Prop} :
    cofinalReal M P ↔ ¬ cone M (fun x => ¬ P x) := by
  constructor
  · rintro a ⟨c,rc,e⟩
    obtain ⟨x,rx,t,f⟩ := a c rc
    exact e x rx t f
  intro v c rc
  apply Classical.byContradiction
  intro u
  exact v ⟨c,rc,fun x rx t g => u ⟨x,rx,t,g⟩⟩

include h in
theorem cone_cofinal {P : M.obj → Prop} (a : cone M P) : cofinalReal M P := by
  obtain ⟨c,rc,v⟩ := a
  intro y ry
  obtain ⟨x,rx,t,e⟩ := tle_upper h ry rc
  exact ⟨x,rx,t,v x rx e⟩

include h in
theorem across_self {x : M.obj} (rx : real M x) (a : across M p x r) : I M p x r :=
  a x rx ⟨tle_refl h rx,tle_refl h rx⟩

theorem section_cofinal_in (cp : code M p) (rr : real M r)
    (a : cone N (fun x => I N (j.i p) x (j.i r))) :
    cofinalReal M (fun x => I M p x r) := by
  apply cofinal_iff.mpr
  rintro ⟨c,rc,v⟩
  exact (cofinal_iff.mp (cone_cofinal j.outside a))
    ⟨j.i c,(j.real_iff _).mpr rc,(negative_cone j cp rc rr).mpr v⟩

theorem above_false :
    above M b p r false false ↔ ∀ x, real M x → tle M b x → ¬ across M p x r := by
  constructor
  · exact fun e x rx t a => Bool.false_ne_true ((e x rx t).mp a)
  · exact fun e x rx t => iff_of_false (e x rx t) Bool.false_ne_true

/-- The common search and rank certificates transport a negative cone
of the invariant intersection, including its original inner base. -/
theorem across_negative (cq : code M q) (a : absoluteness M p q)
    (rb : real M b) (rr : real M r) :
    (∀ x, real N x → tle N (j.i b) x → ¬ across N (j.i p) x (j.i r)) ↔
      ∀ x, real M x → tle M b x → ¬ across M p x r :=
  above_false.symm.trans (((across_ranks j cq a b r rb rr false false).2).trans above_false)

theorem across_cofinal_in (cq : code M q) (a : absoluteness M p q) (rr : real M r)
    (v : cofinalReal N (fun x => across N (j.i p) x (j.i r))) :
    cofinalReal M (fun x => across M p x r) := by
  apply cofinal_iff.mpr
  rintro ⟨c,rc,t⟩
  exact cofinal_iff.mp v ⟨j.i c,(j.real_iff _).mpr rc,(across_negative j cq a rc rr).mpr t⟩

include h in
theorem across_coded_cofinal (a : absoluteness M p q) (rr : real M r)
    (v : cofinalReal M (fun x => across M p x r)) :
    cofinalReal M (fun x => I M q x r) := by
  intro x rx
  obtain ⟨y,ry,t,s⟩ := v x rx
  exact ⟨y,ry,t,(a (same h) ry rr).mpr s⟩

end Brief824.Degree
