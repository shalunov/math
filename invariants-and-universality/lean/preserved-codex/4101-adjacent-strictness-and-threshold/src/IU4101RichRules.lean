import IU4101RichLimit
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Rich
open IU823FO IU4101ChartLift IU4101Chart IU4101LimitLocation
open IU4101InternalCollapse IU4102.Native IU4103
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4000000
variable {A : WiringData M} {a W I F U D F' U' D' i j R : M.obj}


/-- Each strict one-sided difference in two sampled subsets is
witnessed at an actual digit of the corresponding earlier stream. -/
def Separates (I F F' : M.obj) :=
  ∀ i j, i ∈ I → IU4102.succ j i → ∀ k l : N M,
    (∃ x, x ∈ rawPath i F k ∧ x ∉ rawPath i F' l) →
      ∃ d : N M, rawPath j F d ∈ rawPath i F k ∧ rawPath j F d ∉ rawPath i F' l

theorem separates_physical (lay : Layout A a W)
    (X : Realized A a W I F U D) (Y : Realized A a W I F' U' D')
    (sep : Separates I F F') : Separates I U U' := by
  intro i j ii sj k l h
  obtain ⟨d,e⟩ := (X.logical lay ii _).mp ⟨k,rfl⟩
  obtain ⟨d',e'⟩ := (Y.logical lay ii _).mp ⟨l,rfl⟩
  rw [← e,← e'] at h ⊢
  obtain ⟨m,a,b⟩ := sep i j ii sj d d' h
  obtain ⟨n,nm⟩ := (X.logical lay (X.ordI.1 i ii j (succMem sj)) _).mpr ⟨m,rfl⟩
  exact ⟨n,nm.symm ▸ a,nm.symm ▸ b⟩

theorem successor_compare (lay : Layout A a W)
    (X : Realized A a W I F U D) (Y : Realized A a W I F' U' D')
    (sep : Separates I U U') (rev : Separates I U' U)
    (ii : i ∈ I) (sj : IU4102.succ j i)
    (prev : TagMatch A R U U' j) (twin : TwinAll R j) (k l : N M) :
    NextRule A R i j D D' k l ↔ rawPath i U k = rawPath i U' l ∧ Parents A R i k l := by
  refine and_congr_left (fun _ => ?_)
  constructor
  · intro h
    apply M.ext
    intro x
    constructor
    · intro xs
      apply Classical.byContradiction
      intro miss
      obtain ⟨d,ds,dt⟩ := sep i j ii sj k l ⟨x,xs,miss⟩
      obtain ⟨e,et,link⟩ := h.1 d ((X.mask lay.H ii sj k d).mpr ds)
      exact dt (((prev d e).mp link).1.symm ▸ (Y.mask lay.H ii sj l e).mp et)
    · intro xt
      apply Classical.byContradiction
      intro miss
      obtain ⟨e,et,es⟩ := rev i j ii sj l k ⟨x,xt,miss⟩
      obtain ⟨d,ds,link⟩ := h.2 e ((Y.mask lay.H ii sj l e).mpr et)
      exact es (((prev d e).mp link).1 ▸ (X.mask lay.H ii sj k d).mp ds)
  · intro eq
    constructor
    · intro d dk
      obtain ⟨e,_,link⟩ := twin.1 d trivial
      refine ⟨e,(Y.mask lay.H ii sj l e).mpr ?_,link⟩
      rw [← eq,← ((prev d e).mp link).1]
      exact (X.mask lay.H ii sj k d).mp dk
    · intro e el
      obtain ⟨d,_,link⟩ := twin.2 e trivial
      refine ⟨d,(X.mask lay.H ii sj k d).mpr ?_,link⟩
      rw [eq,((prev d e).mp link).1]
      exact (Y.mask lay.H ii sj l e).mp el

theorem rule_compare (lay : Layout A a W)
    (X : Realized A a W I F U D) (Y : Realized A a W I F' U' D')
    (sep : Separates I U U') (rev : Separates I U' U)
    (ii : i ∈ I) (prev : ∀ r, r ∈ i → TagMatch A R U U' r)
    (twin : ∀ r, r ∈ i → TwinAll R r) (k l : N M) :
    PairRule A R i D D' k l ↔ rawPath i U k = rawPath i U' l ∧
      ∀ j, IU4102.succ j i → Parents A R i k l := by
  classical
  have base (z : IU4102.void i) : rawPath i U k = rawPath i U' l ↔
      rawPath i D k = rawPath i D' l := by
    obtain ⟨g,s⟩ := X.base ii z k
    obtain ⟨h,t⟩ := Y.base ii z l
    exact bitSupportExact lay.H g h s t
  have succ (j : M.obj) (sj : IU4102.succ j i) := successor_compare lay X Y sep rev ii sj
    (prev j (succMem sj)) (twin j (succMem sj)) k l
  constructor
  · intro h
    refine ⟨?_,fun j sj => (h.2.1 j sj).2⟩
    by_cases z : IU4102.void i
    · exact (base z).mpr (h.1 z)
    by_cases s : ∃ j, IU4102.succ j i
    · obtain ⟨j,sj⟩ := s
      exact ((succ j sj).mp (h.2.1 j sj)).1
    · exact limit_reflect lay X Y ii ⟨z,s⟩ prev (h.2.2 ⟨z,s⟩)
  · rintro ⟨eq,p⟩
    exact ⟨fun z => (base z).mp eq,fun j sj => (succ j sj).mpr ⟨eq,p j sj⟩,
      fun li => limit_compare lay X Y ii li prev eq⟩

end IU4101Rich
