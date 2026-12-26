import Lex843
open IU842
noncomputable section
namespace IU843FO
universe u
variable {V : Type u} [S : L.Structure V] {z w X m i j x y r R : V}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4200

def Band (X m R i x : V) :=
  ∃ a b l u, Lower X i x a ∧ Upper X i x b ∧ G m a l ∧ G m b u ∧ ¬ e l R ∧ e u R

variable (Z : ZF z w)
include Z

theorem band_iff (lm : law z w (allY X) m) (R i x : V) :
    Band X m R i x ↔ ¬ e (mass Z m (leftSet Z X i x)).val R ∧
      e (mass Z m (rightSet Z X i x)).val R := by
  constructor
  · rintro ⟨a,b,l,u,la,ub,al,bu,v⟩
    have aa : a = leftSet Z X i x := Z.ext (fun t => (la t).trans (left_mem Z X i x t).symm)
    have bb : b = rightSet Z X i x := Z.ext (fun t => (ub t).trans (right_mem Z X i x t).symm)
    subst a b
    rw [Z.valMass lm al,Z.valMass lm bu]
    exact v
  · exact fun h => ⟨_,_,_,_,left_mem Z _ _ _,right_mem Z _ _ _,Z.atMass lm (lc Z _ _ _),
      Z.atMass lm (rc Z _ _ _),h⟩

theorem root_lr (X x : V) :
    leftSet Z X z x = z ∧ rightSet Z X z x = X := by
  have no (x y : V) : ¬ Prior z x y := fun ⟨_,a,_⟩ => Z.empty _ a
  constructor <;> apply Z.ext <;> intro t
  · rw [left_mem Z]
    exact iff_of_false (fun h => no _ _ h.2) (Z.empty t)
  · rw [right_mem Z]
    exact and_iff_left (no _ _)

theorem find_band (cantor : ∀ x, e x X ↔ sub x w)
    (pm : prob z w (allY X) X m) (low : ¬e z R) (high : e (1 : Mass Z).val R)
    (ni : N w i) : ∃ x, e x X ∧ Band X m R i x := by
  have : Nonempty V := ⟨z⟩
  apply Z.induct (fun i => ∃ x, e x X ∧ Band X m R i x) (by fm) _ _ i ni
  · refine ⟨z,(cantor z).mpr (fun a ha => (Z.empty a ha).elim),?_⟩
    rw [band_iff Z pm.1,(root_lr Z _ _).1,(root_lr Z _ _).2,Z.massZero pm.1,Z.massOne pm]
    exact ⟨low,high⟩
  rintro j k nj jk ⟨x,_,ix⟩
  obtain ⟨a,b,s⟩ := Z.sides cantor nj x
  obtain ⟨u,v,t⟩ := split_prefix Z nj jk s
  rw [band_iff Z pm.1] at ix
  by_cases hit : e (mass Z m (rightSet Z X k a)).val R
  · exact ⟨a,s.1,(band_iff Z pm.1 _ _ _).mpr ⟨by rw [u]; exact ix.1,hit⟩⟩
  · exact ⟨b,s.2.1,(band_iff Z pm.1 _ _ _).mpr ⟨by rwa [← t],by rw [v]; exact ix.2⟩⟩

theorem band_coherent (lm : law z w (allY X) m)
    (up : ∀ a b : Mass Z, a ≤ b → e a.val R → e b.val R)
    (ni : N w i) (nj : N w j) (x' : Band X m R i x) (y' : Band X m R j y)
    (k : V) (ki : e k i) (kj : e k j) : e k x ↔ e k y := by
  have : Nonempty V := ⟨z⟩
  by_contra no
  obtain ⟨a,_,⟨ai,aj,d⟩,min⟩ := Z.subsetLeast
    (fun a => e a i ∧ e a j ∧ ¬ (e a x ↔ e a y)) (by fm) ⟨k,Z.natSub ni _ ki,ki,kj,no⟩
  have ag : agrees a x y := fun t h => Classical.byContradiction fun ne =>
    min _ h ⟨Z.transNat ni _ ai _ h,Z.transNat nj _ aj _ h,ne⟩
  have sep {i j x y} (ni : N w i) (nj : N w j) (xi : Band X m R i x) (yj : Band X m R j y)
      (ai : e a i) (aj : e a j) (ag : agrees a x y) (ax : ¬e a x) (ay : e a y) : False := by
    have l : sub (rightSet Z X i x) (leftSet Z X j y) := by
      intro t ht
      obtain ⟨tc,nt⟩ := (right_mem Z _ _ _ t).mp ht
      refine (left_mem Z _ _ _ t).mpr ⟨tc,?_⟩
      have sub : sub a i := Z.transNat ni _ ai
      rcases (prior_cases Z ni x t).resolve_left nt with h|h
      · exact ⟨a,aj,(h.symm.restrict sub).trans ag,mt (h _ ai).mpr ax,ay⟩
      obtain ⟨b,bi,tb,nb,bx⟩ := h
      rcases Z.tri (Z.natSub ni _ bi) (Z.natSub ni _ ai) with ba|rfl|ab
      · exact ⟨b,Z.transNat nj _ aj _ ba,tb.trans (ag.restrict
          (Z.transNat (Z.natSub nj _ aj) _ ba)),nb,(ag _ ba).mp bx⟩
      · exact (ax bx).elim
      · exact ⟨a,aj,(tb.restrict (Z.transNat (Z.natSub ni _ bi) _ ab)).trans ag,
          mt (tb _ ab).mp ax,ay⟩
    exact ((band_iff Z lm _ _ _).mp yj).1 (up _ _ (Z.massMono lm l (lc Z _ _ _))
      ((band_iff Z lm _ _ _).mp xi).2)
  by_cases ax : e a x
  · exact sep nj ni y' x' aj ai ag.symm (fun ay => d (iff_of_true ax ay)) ax
  exact sep ni nj x' y' ai aj ag ax (Classical.byContradiction fun ay => d (iff_of_false ax ay))

theorem interval_mass {a : V} (lm : law z w (allY X) m)
    (ni : N w i) (ca : cyl X i x a) :
    mass Z m (leftSet Z X i x) + mass Z m a = mass Z m (rightSet Z X i x) := by
  apply Z.massSplit lm (lc Z _ _ _) (fun v h => ((ca v).mp h).1) (rc Z _ _ _)
  · exact fun t h u => ((left_mem Z _ _ _ t).mp h).2.ne ((ca _).mp u).2.symm
  intro t
  rw [right_mem Z,left_mem Z,ca]
  constructor
  · rintro ⟨tc,nt⟩
    exact ((prior_cases Z ni x t).resolve_left nt).elim
      (fun p => .inr ⟨tc,p⟩) (fun p => .inl ⟨tc,p⟩)
  · rintro (⟨tc,p⟩|⟨tc,h⟩)
    · exact ⟨tc,fun q => (prior_chain Z ni ni p q).ne (.refl _ _)⟩
    exact ⟨tc,fun q => q.ne h⟩
end IU843FO
