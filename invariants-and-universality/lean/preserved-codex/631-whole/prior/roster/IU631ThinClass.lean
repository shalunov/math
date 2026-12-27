import IU631Readout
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

def target (M : Model.{u}) := chart (0 : N M) 0 0

theorem targetSlot (M : Model.{u}) : Used (target M) 0 :=
  .inl (by simp [fst,target,chart])

def Miss (z : Real M) (j : N M) (x : Real M) :=
  ∃ i : N M, j ≤ i ∧ ¬ (M.mem (cp 0 i).v x.v ↔ M.mem i.v z.v)

theorem missCode (z : Real M) :
    ∃ T : M.obj, ∀ j x, Test T j x ↔ Miss z j x := by
  let P := fun t => ∃ (j : N M) (x : Real M), t = M.ordered j.v x.v ∧ Miss z j x
  have d : D (base M) P := by
    unfold P Miss
    repeat' cat1
  obtain ⟨T,h⟩ := sep (bound M M.omega (M.power M.omega)) d
  refine ⟨T,fun j x => (h _).trans ?_⟩
  constructor
  · rintro ⟨_,i,y,e,k⟩
    obtain ⟨a,b⟩ := op_inj (M:=M) e
    rwa [N.ext a,Real.ext b]
  · exact fun k => ⟨insidePair j.ok ((M.power_spec _ _).mpr x.sub),j,x,rfl,k⟩

theorem changeOne (x z : Real M) (i : N M) :
    ∃ y : Real M, (¬ (M.mem (cp 0 i).v y.v ↔ M.mem i.v z.v)) ∧
      ∀ a, a ≠ (cp 0 i).v → (M.mem a x.v ↔ M.mem a y.v) := by
  obtain ⟨s,e⟩ := sep M.omega
    (p:=fun a => (a = (cp 0 i).v ∧ ¬ M.mem i.v z.v) ∨
      (a ≠ (cp 0 i).v ∧ M.mem a x.v)) (by fo)
  let y : Real M := ⟨s,fun a h => ((e a).mp h).1⟩
  refine ⟨y,?_,?_⟩
  · change ¬ (M.mem _ s ↔ _)
    rw [e]
    simp [(cp (0 : N M) i).ok]
  · intro a ha
    change M.mem _ _ ↔ M.mem _ s
    rw [e]
    simp only [ha,false_and,false_or]
    exact ⟨fun h => ⟨x.sub _ h,ha,h⟩,fun t => t.2.2⟩

theorem classSmall (z : Real M) :
    Small (target M) (fun x => Tail (col x 0) z) := by
  obtain ⟨T,h⟩ := missCode z
  refine ⟨T,⟨?_,?_⟩,?_⟩
  · intro j x hx
    obtain ⟨i,hi,ne⟩ := (h j x).mp hx
    refine ⟨S i,fun y e => (h j y).mpr ⟨i,hi,fun k => ne ?_⟩⟩
    exact (e _ (targetSlot M) _ (next i)).trans k
  · intro j x n
    let i := cp n j
    obtain ⟨y,miss,keep⟩ := changeOne x z i
    refine ⟨y,?_,(h j y).mpr ⟨i,cpR _ _,miss⟩⟩
    intro s _ k l
    apply keep
    intro eq
    have ki : k = i := (cp_inj (N.ext eq)).2
    rw [ki] at l
    exact nlt (cpL n j) l
  · rintro x ⟨j,e⟩ pass
    obtain ⟨i,hi,k⟩ := (h j x).mp (pass j)
    have u := e i hi
    rw [atCol] at u
    apply k
    unfold bit at u
    by_cases a : M.mem (cp 0 i).v x.v <;> by_cases b : M.mem i.v z.v <;>
      simp_all [nz,Ne.symm nz]

theorem binaryGeneric {κ t : M.obj} (ht : M.mem t κ) (ord : OrderedLaw M κ)
    {p : N M} {P : Real M → Prop} (dp : Coded P)
    (inv : ∀ x y, Twin p x y → (P x ↔ P y)) (ns : ¬ Small p P) :
    Small p (fun x => ¬ P x) := by
  let k := ix M (0 : N M).v t t t
  have ne : k ≠ M.empty := by
    intro h
    have hh : M.mem (M.singleton (0 : N M).v) k := (M.pair_spec _ _ _).mpr (.inl rfl)
    exact M.empty_spec _ (h ▸ hh)
  let f := fun x => if P x then k else M.empty
  have d := V.ite dp (V.const k) (V.const M.empty)
  obtain ⟨G,g⟩ := replace (M.power M.omega) ((V.root M).ord d)
  have graph (u) : M.mem u G ↔ ∃ x : Real M, u = M.ordered x.v (f x) := by
    rw [g]
    constructor
    · rintro ⟨a,ha,e⟩
      let r : Real M := ⟨a,(M.power_spec _ _).mp ha⟩
      refine ⟨r,?_⟩
      change u = M.ordered a (f (view M a)) at e
      rwa [show view M a = r from view_eq r] at e
    · rintro ⟨x,rfl⟩
      exact ⟨_,(M.power_spec _ _).mpr x.sub,by rw [view_eq]⟩
  obtain ⟨v,s⟩ := ord p f ⟨G,graph⟩ (by
    intro x
    unfold f
    split
    · exact .inr ⟨_,_,_,_,(0 : N M).ok,ht,ht,ht,rfl⟩
    · exact .inl rfl) (by intro x y e; simp only [f,inv x y e])
  have kv : k = v := Classical.byContradiction fun h =>
    ns (shrink s (fun x hx => by simpa only [f,ite_eq_left hx] using h))
  apply shrink s
  intro x hx
  simpa only [f,ite_eq_right hx,← kv] using ne.symm

end IU631FO
