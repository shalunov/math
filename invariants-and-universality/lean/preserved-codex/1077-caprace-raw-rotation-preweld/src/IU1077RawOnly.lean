import IU1077NormalReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- On the literal local tags, add only the raw crossed seam. -/
inductive RawOnly : D.NormalCorner → D.NormalCorner → Prop
  | seam (i j : D.Occ) : D.Stroke .raw i j → RawOnly (D.normalBefore i) (D.normalAfter j)

theorem rawOnly_iff (v w : D.NormalCorner) :
    D.RawOnly v w ↔
      ∃ i j : D.Occ, D.Stroke .raw i j ∧ v = D.normalBefore i ∧ w = D.normalAfter j := by
  constructor
  · intro h
    cases h with
    | seam i j e => exact ⟨i,j,e,rfl,rfl⟩
  rintro ⟨i,j,h,rfl,rfl⟩
  exact .seam i j h

abbrev PreWeld := Quot D.RawOnly
def preClass : D.NormalCorner → D.PreWeld := Quot.mk _

theorem preClass_eq (v w : D.NormalCorner) :
    D.preClass v = D.preClass w ↔ Relation.EqvGen D.RawOnly v w :=
  ⟨Quot.eqvGen_exact,Quot.eqvGen_sound⟩

theorem rawOnly_endpoints {i j : D.Occ} (h : D.Stroke .raw i j) :
    Relation.EqvGen D.RawOnly (D.normalBefore i) (D.normalAfter j) ∧
    Relation.EqvGen D.RawOnly (D.normalAfter i) (D.normalBefore j) :=
  ⟨.rel _ _ (.seam i j h),.symm _ _ (.rel _ _ (.seam j i h.symm))⟩

/-- An initial raw step crosses the endpoints. Each additional bank
step crosses them by literal tag equality, and the next raw step
crosses them back by a seam. -/
theorem rawOnly_chain {i j : D.Occ} {w : List (Hue × D.Occ)} (p : D.Chain i w j) :
    Relation.EqvGen D.RawOnly (D.normalBefore i) (D.normalAfter j) ∧
    Relation.EqvGen D.RawOnly (D.normalAfter i) (D.normalBefore j) := by
  induction p with
  | first h => exact D.rawOnly_endpoints h
  | @append w j k l _ b d ih =>
    have bank := D.normal_bank ((D.bank_some j k).mpr b)
    have seam := D.rawOnly_endpoints (i := k) (j := l) d
    rw [bank.1,bank.2] at ih
    exact ⟨.trans _ _ _ ih.1 seam.1,.trans _ _ _ ih.2 seam.2⟩

theorem rawOnly_follows {i j : D.Occ} {w : List (Hue × D.Occ)} {n : ℕ}
    (p : D.Follows i w j) (hw : w.map Prod.fst = colours n) :
    w.length = 2*n+1 ∧
    Relation.EqvGen D.RawOnly (D.normalBefore i) (D.normalAfter j) ∧
    Relation.EqvGen D.RawOnly (D.normalAfter i) (D.normalBefore j) := by
  refine ⟨?_,D.rawOnly_chain (p.toChain hw)⟩
  have he := congrArg List.length hw
  simp [colours] at he
  omega

theorem rawOnly_pair (a : D.Address) :
    Relation.EqvGen D.RawOnly (D.normalBefore (D.site a)) (D.normalAfter (D.site (D.pair a))) ∧
    Relation.EqvGen D.RawOnly (D.normalAfter (D.site a)) (D.normalBefore (D.site (D.pair a))) := by
  obtain ⟨w,⟨p,⟨n,h,_⟩,_⟩,_⟩ := D.pair_certificate a
  exact (D.rawOnly_follows p h).2

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
