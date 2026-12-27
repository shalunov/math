import IU631Order
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

variable {κ I : M.obj}

def select (M : Model.{u}) (κ I x : M.obj) := pick M.empty (Readout M κ I x)
theorem selectSpec (l : Linear M κ) (I x : M.obj) :
    Readout M κ I x (select M κ I x) := by
  obtain ⟨u,h,e⟩ := functionalRead l I x
  rwa [select,pick_spec h e]

theorem selectV (κ I : M.obj) (ha : V A a) :
    V A (fun t => select M κ I (a t)) := by
  apply V.pick (r:=fun t z => Readout M κ I (a t) z) (V.const _)
  unfold Readout First Query ix
  fo

def IndexVal (M : Model.{u}) (κ y : M.obj) :=
  y = M.empty ∨ ∃ p a b c, M.mem p M.omega ∧ M.mem a κ ∧ M.mem b κ ∧ M.mem c κ ∧
    y = ix M p a b c

theorem readGraph (l : Linear M κ) (I : M.obj) :
    ∃ G, (∀ t, M.mem t G ↔ ∃ x : Real M, t = M.ordered x.v (select M κ I x.v)) ∧
      ∀ x : Real M, IndexVal M κ (select M κ I x.v) := by
  obtain ⟨G,h⟩ := replace (M.power M.omega) ((V.root M).ord (selectV κ I (V.root M)))
  refine ⟨G,fun t => (h t).trans ?_,?_⟩
  · exact ⟨fun ⟨x,hx,e⟩ => ⟨⟨x,(M.power_spec _ _).mp hx⟩,e⟩,
      fun ⟨x,e⟩ => ⟨x.v,(M.power_spec _ _).mpr x.sub,e⟩⟩
  · intro x
    rcases selectSpec l I x.v with q|⟨p,a,b,c,f,e⟩
    · exact .inl q.1
    · exact .inr ⟨p,a,b,c,f.1.1,f.1.2.1,f.1.2.2.1,f.1.2.2.2.1,e⟩

theorem selectCongr (l : Linear M κ) {X Y : M.obj}
    (e : ∀ p a b c, Query M κ I X p a b c ↔ Query M κ I Y p a b c) :
    select M κ I X = select M κ I Y := by
  obtain ⟨t,_,h⟩ := functionalRead l I Y
  have eq := selectSpec l I X
  unfold Readout First at eq
  simp only [e] at eq
  exact (h _ eq).trans (h _ (selectSpec l I Y)).symm

theorem ixInj {p a b c q d e f : M.obj} (h : ix M p a b c = ix M q d e f) :
    p = q ∧ a = d ∧ b = e ∧ c = f := by
  obtain ⟨j,u⟩ := op_inj (M:=M) h
  obtain ⟨k,v⟩ := op_inj (M:=M) u
  exact ⟨j,k,op_inj (M:=M) v⟩

/-- The ordinary invariant ordered readout fact for graphs that belong to the model.
The possible values are the lexicographic index set and its extra default. -/
def OrderedLaw (M : Model.{u}) (κ : M.obj) :=
  ∀ (p : N M) (f : Real M → M.obj),
    (∃ G, ∀ t, M.mem t G ↔ ∃ x : Real M, t = M.ordered x.v (f x)) →
    (∀ x, IndexVal M κ (f x)) →
    (∀ x y, Twin p x y → f x = f y) →
    ∃ v, Small p (fun x => f x ≠ v)

def BaireLaw (M : Model.{u}) :=
  ∀ (p : N M) (T U : M.obj), Schedule p T → Schedule p U →
    ∃ x, Pass T x ∧ Pass U x

theorem unionByReadout (l : Linear M κ) (ord : OrderedLaw M κ) (baire : BaireLaw M)
    (p : N M) (I : M.obj)
    (inv : ∀ x y, Twin p x y → ∀ r a b c, Query M κ I x.v r a b c ↔ Query M κ I y.v r a b c)
    (sm : ∀ r a b c, Small p (fun x => Query M κ I x.v r a b c)) :
    Small p (fun x => ∃ r a b c, Query M κ I x.v r a b c) := by
  obtain ⟨G,g,v⟩ := readGraph l I
  obtain ⟨u,s⟩ := ord p (fun x => select M κ I x.v) ⟨G,g⟩ v
    (fun _ _ e => selectCongr l (inv _ _ e))
  apply shrink s
  rintro x ⟨r,a,b,c,h⟩ eq
  rcases selectSpec l I x.v with t|⟨r',a',b',c',_,ixeq⟩
  · exact t.2 ⟨r,a,b,c,h⟩
  · obtain ⟨T,d,avoid⟩ := sm r' a' b' c'
    obtain ⟨U,e,out⟩ := s
    obtain ⟨y,ht,hu⟩ := baire p T U d e
    have ye : select M κ I y.v = u := Classical.byContradiction fun ne => out y ne hu
    rcases selectSpec l I y.v with t|⟨r₁,a₁,b₁,c₁,f₁,e₁⟩
    · have bad : M.empty = ix M r' a' b' c' :=
        t.1.symm.trans (ye.trans (eq.symm.trans ixeq))
      have k : M.mem (M.singleton r') (ix M r' a' b' c') :=
        (M.pair_spec _ _ _).mpr (.inl rfl)
      exact M.empty_spec _ (bad.symm ▸ k)
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := ixInj (M:=M)
        (e₁.symm.trans (ye.trans (eq.symm.trans ixeq)))
      exact avoid _ f₁.1 ht

/-- Compile the parameterized relation on the roster into a single internal set. -/
def Family (M : Model.{u}) := Real M → N M → M.obj → M.obj → M.obj → Prop
def CodedFamily (M : Model.{u}) (P : Family M) :=
  D (base M) (fun t => ∃ (x : Real M) (r : N M) (a b c : M.obj),
    t = M.ordered x.v (ix M r.v a b c) ∧ P x r a b c)

theorem familySet {P : Family M} (dp : CodedFamily M P) (κ : M.obj) :
    ∃ I, ∀ x : Real M, ∀ r a b c,
      Query M κ I x.v r a b c ↔ M.mem r M.omega ∧ M.mem a κ ∧ M.mem b κ ∧ M.mem c κ ∧
        P x (asN M r) a b c := by
  obtain ⟨I,h⟩ := sep (bound M (M.power M.omega) (IX M κ)) dp
  refine ⟨I,?_⟩
  intro x r a b c
  unfold Query
  rw [h]
  constructor
  · rintro ⟨hr,ha,hb,hc,_,y,q,d,e,f,j,u⟩
    obtain ⟨ex,eq⟩ := op_inj (M:=M) j
    obtain ⟨er,rfl,rfl,rfl⟩ := ixInj (M:=M) eq
    rw [er,asN_v,Real.ext ex]
    exact ⟨q.ok,ha,hb,hc,u⟩
  · rintro ⟨hr,ha,hb,hc,u⟩
    refine ⟨hr,ha,hb,hc,insidePair ((M.power_spec _ _).mpr x.sub)
      (insidePair hr (insidePair ha (insidePair hb hc))),x,⟨r,hr⟩,a,b,c,rfl,?_⟩
    exact (show asN M r = ⟨r,hr⟩ from asN_v ⟨r,hr⟩) ▸ u

end IU631FO
