import IUMarkedFreezeTheorem947Stock

namespace InvariantsUniversality.MarkedRank
open Set Function MeasureTheory
open JPCube (Cantor)
open MarkedFreeze (BorelRed)
open scoped Classical
noncomputable section

/-- Models on ℕ of the fixed countable language with independent unary
predicate symbols indexed by ℕ. A code reads predicate k on element n. -/
abbrev UnaryModels := ℕ→ℕ→Bool

def unaryIso (X Y : UnaryModels) : Prop :=
  ∃ p : Equiv.Perm ℕ,∀ k n,X k n=Y k (p n)

def repeatNames (x : RankOne) (n : ℕ) : Cantor := x (Nat.unpair n).1

theorem repeatNames_range (x : RankOne) : range (repeatNames x)=range x := by
  ext z
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨(Nat.unpair n).1,rfl⟩
  · rintro ⟨n,rfl⟩
    exact ⟨Nat.pair n 0,by simp [repeatNames]⟩

theorem repeatNames_fiber_embeddings {x y : RankOne} {a : Cantor} (h : range x=range y) :
    ∃ p : {n // repeatNames x n=a}→{n // repeatNames y n=a},Injective p := by
  by_cases ha : a∈range y
  · obtain ⟨m,hm⟩ := ha
    refine ⟨fun n=>⟨Nat.pair m n.val,by simpa [repeatNames] using hm⟩,?_⟩
    intro i j hij
    have e := congrArg Subtype.val hij
    change Nat.pairEquiv (m,i.val)=Nat.pairEquiv (m,j.val) at e
    have he := Nat.pairEquiv.injective e
    exact Subtype.ext (congrArg Prod.snd he)
  · have hempty (n : {n // repeatNames x n=a}) : False :=
      ha (h ▸ (show a∈range x from ⟨(Nat.unpair n.val).1,n.property⟩))
    exact ⟨fun n=>(hempty n).elim,fun n _ _=>(hempty n).elim⟩

theorem repeatNames_fiber_equiv {x y : RankOne} (h : range x=range y) (a : Cantor) :
    Nonempty ({n // repeatNames x n=a} ≃ {n // repeatNames y n=a}) := by
  obtain ⟨f,hf⟩ := repeatNames_fiber_embeddings (a:=a) h
  obtain ⟨g,hg⟩ := repeatNames_fiber_embeddings (a:=a) h.symm
  exact Cardinal.eq.mp (le_antisymm (Cardinal.mk_le_of_injective hf)
    (Cardinal.mk_le_of_injective hg))

def unaryCode (x : RankOne) : UnaryModels := fun k n=>repeatNames x n k

theorem unaryCode_measurable : Measurable unaryCode :=
  measurable_pi_iff.mpr fun k=>measurable_pi_iff.mpr fun n=>
    (measurable_pi_apply k).comp (measurable_pi_apply (Nat.unpair n).1)

theorem unaryCode_exact (x y : RankOne) :
    jOne x y ↔ unaryIso (unaryCode x) (unaryCode y) := by
  constructor
  · intro h
    let e (c : Cantor) := (repeatNames_fiber_equiv h c).some
    exact ⟨Equiv.ofFiberEquiv e,fun k n=>congrFun (Equiv.ofFiberEquiv_map e n).symm k⟩
  · rintro ⟨p,hp⟩
    have h (n : ℕ) : repeatNames x n=repeatNames y (p n) := funext fun k=>hp k n
    unfold jOne
    rw [←repeatNames_range x,←repeatNames_range y]
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨p i,(h i).symm⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨i,rfl⟩ := p.surjective j
      exact ⟨i,h i⟩

theorem jOne_classifiable_unary : BorelRed jOne unaryIso :=
  ⟨unaryCode,unaryCode_measurable,unaryCode_exact⟩

end
end InvariantsUniversality.MarkedRank

#print axioms InvariantsUniversality.MarkedRank.jOne_classifiable_unary
