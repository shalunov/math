import IU611BranchLevels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

def Prefix (M : Sets.{u}) (x n i : M.obj) :=
  ∀ j, M.mem j i ↔ M.mem j n ∧ M.atPair x j M.one

theorem prefixExists (x n : M.obj) : ∃ i, Prefix M x n i :=
  separate n (P:=fun j => M.atPair x j M.one) (by repeat' foStep)

theorem Prefix.unique (u : Prefix M x n i) (v : Prefix M x n j) : i = j :=
  z.ext _ _ (fun _ => (u _).trans (v _).symm)

omit z in
theorem Prefix.sub (u : Prefix M x n i) : M.sub i n :=
  fun _ m => ((u _).mp m).1

theorem Prefix.zero (u : Prefix M x n i) (k : ¬ M.atPair x n M.one) :
    Prefix M x (M.succ n) i := by
  intro j
  rw [u,succMem]
  refine ⟨fun l => ⟨.inl l.1,l.2⟩,?_⟩
  rintro ⟨h|rfl,e⟩
  · exact ⟨h,e⟩
  exact False.elim (k e)

theorem Prefix.one (u : Prefix M x n i) (k : M.atPair x n M.one) :
    Prefix M x (M.succ n) (adjoin M n i) := by
  intro j
  rw [adjoinH,u,succMem]
  constructor
  · rintro (h|rfl)
    · exact ⟨.inl h.1,h.2⟩
    exact ⟨.inr rfl,k⟩
  rintro ⟨h|rfl,e⟩
  · exact .inl ⟨h,e⟩
  exact .inr rfl

def Tail (M : Sets.{u}) (x y n : M.obj) :=
  ∀ i, M.mem i M.omega → ¬ M.mem i n → (M.atPair x i M.one ↔ M.atPair y i M.one)

def Often (M : Sets.{u}) (x y : M.obj) :=
  ∀ j, M.mem j M.omega → ∃ i, M.mem i M.omega ∧ ¬ M.mem i j ∧
    ¬ M.atPair x i M.one ∧ M.atPair y i M.one

theorem natLe (hi : M.mem i M.omega) (hj : M.mem j M.omega) : ¬ M.mem i j ↔ M.sub j i := by
  refine ⟨fun h => ?_,fun s k => irreflexive i (s _ k)⟩
  rcases (omegaOrdinal M).2.2 _ _ hi hj with rfl|u|u
  · exact subRefl _
  · exact False.elim (h u)
  exact (natOrdinal hi).1 _ u

theorem maxNat (hi : M.mem i M.omega) (hj : M.mem j M.omega) :
    ∃ k, M.mem k M.omega ∧ M.sub i k ∧ M.sub j k := by
  rcases (omegaOrdinal M).2.2 _ _ hi hj with rfl|u|u
  · exact ⟨_,hi,subRefl _,subRefl _⟩
  · exact ⟨_,hj,(natOrdinal hj).1 _ u,subRefl _⟩
  exact ⟨_,hi,subRefl _,(natOrdinal hi).1 _ u⟩

theorem oneAt (m : M.Map x M.omega M.two) (hn : M.mem n M.omega) :
    M.atPair x n M.one ↔ M.app x n = M.one :=
  ⟨fun k => (val (graph m) k).2.symm,fun e => e ▸ (m.2 _ hn).2⟩

theorem tailOf (m : M.Map x M.omega M.two) (k : M.Map y M.omega M.two)
    (e : E0 M x y) : ∃ n, M.mem n M.omega ∧ Tail M x y n := by
  obtain ⟨_,h,w⟩ := e
  refine ⟨_,h,?_⟩
  intro i hi t
  rw [oneAt m hi,oneAt k hi,w _ hi t]

theorem oftenOf (m : M.Map x M.omega M.two) (k : M.Map y M.omega M.two)
    (e : ¬ E0 M x y) : Often M x y ∨ Often M y x := by
  have low {x y} (l : ¬ Often M x y) :
      ∃ n, M.mem n M.omega ∧ ∀ i, M.mem i M.omega → ¬ M.mem i n →
        M.atPair y i M.one → M.atPair x i M.one := by
    apply Classical.byContradiction
    intro no
    apply l
    intro i hi
    apply Classical.byContradiction
    intro u
    exact no ⟨_,hi,fun _ a b c => Classical.byContradiction fun h => u ⟨_,a,b,h,c⟩⟩
  by_cases ne : Often M x y
  · exact .inl ne
  right
  apply Classical.byContradiction
  intro no
  obtain ⟨_,p,w⟩ := low ne
  obtain ⟨_,q,v⟩ := low no
  obtain ⟨_,h,s,t⟩ := maxNat p q
  apply e
  refine ⟨_,h,?_⟩
  intro i hi n
  have r : M.app x i = M.one ↔ M.app y i = M.one :=
    (oneAt m hi).symm.trans (Iff.trans ⟨v _ hi (fun g => n (t _ g)),w _ hi (fun g => n (s _ g))⟩
      (oneAt k hi))
  rcases bitCases (m.2 _ hi).1 with a|a
  · rcases bitCases (k.2 _ hi).1 with b|b
    · exact a.trans b.symm
    exact (r.mpr b).trans b.symm
  exact a.trans (r.mp a).symm

end IU611.Fusion
