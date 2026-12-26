import Singular843
open IU842
noncomputable section
namespace IU843FO
universe u
variable {V : Type u} [S : L.Structure V] {z w X i j k x y t u v a b : V}
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

def Prior (i x y : V) := ∃ k, e k i ∧ agrees k x y ∧ ¬ e k x ∧ e k y
def Lower (X i x a : V) := ∀ t, e t a ↔ e t X ∧ Prior i t x
def Upper (X i x b : V) := ∀ t, e t b ↔ e t X ∧ ¬ Prior i x t

theorem Prior.extend (p : Prior i x y) (ij : sub i j) : Prior j x y := by
  obtain ⟨k,ki,h⟩ := p
  exact ⟨k,ij _ ki,h⟩

theorem Prior.ne (p : Prior i x y) (ag : agrees i x y) : False := by
  obtain ⟨k,ki,_,nx,ky⟩ := p
  exact nx ((ag k ki).mpr ky)

variable (Z : ZF z w)
include Z

theorem prior_swap (ni : N w i) (ag : agrees i x y) :
    (Prior i t x ↔ Prior i t y) ∧ (Prior i x t ↔ Prior i y t) := by
  have aux {a b c d} (ab : agrees i a b) (cd : agrees i c d) (p : Prior i a c) :
      Prior i b d := by
    obtain ⟨k,ki,ac,ak,ck⟩ := p
    have sub := Z.transNat ni _ ki
    exact ⟨k,ki,(ab.symm.restrict sub).trans (ac.trans (cd.restrict sub)),
      mt (ab _ ki).mpr ak,(cd _ ki).mp ck⟩
  exact ⟨⟨aux (.refl _ _) ag,aux (.refl _ _) ag.symm⟩,⟨aux ag (.refl _ _),aux ag.symm (.refl _ _)⟩⟩

theorem prior_chain (ni : N w i) (nj : N w j) (p : Prior i x y) (q : Prior j y t) :
    Prior i x t := by
  obtain ⟨a,ai,xy,an,ay⟩ := p
  obtain ⟨b,bj,yt,bn,bt⟩ := q
  have na := Z.natSub ni _ ai
  have nb := Z.natSub nj _ bj
  rcases Z.tri na nb with ab|rfl|ba
  · exact ⟨a,ai,xy.trans (yt.restrict (Z.transNat nb _ ab)),an,(yt _ ab).mp ay⟩
  · exact (bn ay).elim
  · exact ⟨b,Z.transNat ni _ ai _ ba,(xy.restrict (Z.transNat na _ ba)).trans yt,
      mt (xy _ ba).mp bn,bt⟩

theorem prior_cases (ni : N w i) (x y : V) :
    Prior i x y ∨ agrees i x y ∨ Prior i y x := by
  have : Nonempty V := ⟨z⟩
  by_cases ag : agrees i x y
  · exact .inr (.inl ag)
  unfold agrees at ag
  simp only [not_forall] at ag
  obtain ⟨k,ki,diff⟩ := ag
  obtain ⟨a,_,⟨ai,ne⟩,min⟩ := Z.subsetLeast
    (fun v => e v i ∧ ¬ (e v x ↔ e v y)) (by fm) ⟨k,Z.natSub ni _ ki,ki,diff⟩
  have u : agrees a x y := fun v va =>
    Classical.byContradiction fun d => min v va ⟨Z.transNat ni _ ai _ va,d⟩
  by_cases h : e a x
  · exact .inr (.inr ⟨a,ai,u.symm,fun g => ne (iff_of_true h g),h⟩)
  exact .inl ⟨a,ai,u,h,Classical.byContradiction fun g => ne (iff_of_false h g)⟩

theorem prior_apart (ni : N w i) (xy : Prior i x y) (ny : ¬Prior i x t) :
    Prior i t y := by
  rcases (prior_cases Z ni x t).resolve_left ny with ag|tx
  · exact ((prior_swap Z ni ag).2).mp xy
  · exact prior_chain Z ni ni tx xy

omit Z in
theorem prior_succ (_ni : N w i) (ij : succ i j) (x y : V) :
    Prior j x y ↔ Prior i x y ∨ (agrees i x y ∧ ¬ e i x ∧ e i y) := by
  constructor
  · rintro ⟨k,kj,h⟩
    rcases (ij k).mp kj with ki|rfl
    · exact .inl ⟨_,ki,h⟩
    exact .inr h
  · rintro (h|h)
    · exact h.extend fun _ v => (ij _).mpr (.inl v)
    exact ⟨i,(ij _).mpr (.inr rfl),h⟩

theorem lower_ex (X i x : V) : ∃ a, Lower X i x a := by
  have : Nonempty V := ⟨z⟩
  exact Z.sep X (fun t => Prior i t x) (by fm)
theorem upper_ex (X i x : V) : ∃ a, Upper X i x a := by
  have : Nonempty V := ⟨z⟩
  exact Z.sep X (fun t => ¬Prior i x t) (by fm)
def leftSet (Z : ZF z w) (X i x : V) := (lower_ex Z X i x).choose
def rightSet (Z : ZF z w) (X i x : V) := (upper_ex Z X i x).choose
theorem left_mem (X i x : V) : Lower X i x (leftSet Z X i x) := (lower_ex Z X i x).choose_spec
theorem right_mem (X i x : V) : Upper X i x (rightSet Z X i x) := (upper_ex Z X i x).choose_spec
theorem lc (X i x : V) : sub (leftSet Z X i x) X := fun t h => ((left_mem Z _ _ _ t).mp h).1
theorem rc (X i x : V) : sub (rightSet Z X i x) X := fun t h => ((right_mem Z _ _ _ t).mp h).1

theorem between (X : V) (ni : N w i) (p : Prior i x y) :
    sub (rightSet Z X i x) (leftSet Z X i y) := by
  intro a ha
  obtain ⟨ac,v⟩ := (right_mem Z _ _ _ a).mp ha
  exact (left_mem Z _ _ _ a).mpr ⟨ac,prior_apart Z ni p v⟩

theorem prior_upper (X : V) (ni : N w i) (nj : N w j) (p : Prior i x y) :
    sub (rightSet Z X i x) (rightSet Z X j y) := by
  intro a ha
  obtain ⟨ac,v⟩ := (right_mem Z _ _ _ a).mp ha
  exact (right_mem Z _ _ _ a).mpr ⟨ac,fun g => v (prior_chain Z ni nj p g)⟩

theorem cut_pairs (X : V) (ni : N w i) (ag : agrees i x y) :
    leftSet Z X i x = leftSet Z X i y ∧ rightSet Z X i x = rightSet Z X i y := by
  constructor <;> apply Z.ext <;> intro t
  · rw [left_mem Z,left_mem Z,(prior_swap Z ni (t:=t) ag).1]
  · rw [right_mem Z,right_mem Z,(prior_swap Z ni (t:=t) ag).2]

theorem split_prefix (ni : N w i) (ij : succ i j) (s : twoSides X i x a b) :
    leftSet Z X j a = leftSet Z X i x ∧ rightSet Z X j b = rightSet Z X i x ∧
    rightSet Z X j a = leftSet Z X j b := by
  obtain ⟨_,_,xa,xb,na,ib⟩ := s
  refine ⟨?_,?_,?_⟩
  · apply Z.ext; intro t
    rw [left_mem Z,left_mem Z,prior_succ ni ij,(prior_swap Z ni (t:=t) xa).1]
    simp only [na,and_false,or_false]
  · apply Z.ext; intro t
    rw [right_mem Z,right_mem Z,prior_succ ni ij,(prior_swap Z ni (t:=t) xb).2]
    simp only [ib,not_true_eq_false,false_and,and_false,or_false]
  · apply Z.ext; intro t
    rw [right_mem Z,left_mem Z,prior_succ ni ij,prior_succ ni ij,
        ← (prior_swap Z ni (t:=t) xa).2,← (prior_swap Z ni (t:=t) xb).1]
    apply and_congr_right
    intro _
    rcases prior_cases Z ni x t with xt|xt|tx
    · have h : ¬ Prior i t x := fun e => (prior_chain Z ni ni xt e).ne (.refl _ _)
      have g : ¬ agrees i t b := fun v => xt.ne (xb.trans v.symm)
      simp [xt,h,g]
    · have h : ¬ Prior i t x := fun e => e.ne xt.symm
      have k : ¬ Prior i x t := fun e => e.ne xt
      simp [k,h,xa.symm.trans xt,xt.symm.trans xb,na,ib]
    · have h : ¬ Prior i x t := fun e => (prior_chain Z ni ni tx e).ne (.refl _ _)
      have g : ¬ agrees i a t := fun v => tx.ne (xa.trans v).symm
      simp [tx,h,g]
end IU843FO
