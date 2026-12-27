import IU631Interleave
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


def UnarySchedule (T : M.obj) :=
  (∀ j x, Test T j x → ∃ n, ∀ y, PrefixEq n x y → Test T j y) ∧
  (∀ j x n, ∃ y, PrefixEq n x y ∧ Test T j y)

/-- Ordered constancy for one binary input. This statement only quantifies
over graphs present in M and its ordinary prefix dense opens. -/
def SingleLaw (M : Model.{u}) (κ : M.obj) :=
  ∀ (f : Real M → M.obj),
    (∃ G, ∀ t, M.mem t G ↔ ∃ x : Real M, t = M.ordered x.v (f x)) →
    (∀ x, IndexVal M κ (f x)) →
    (∀ x y, Tail x y → f x = f y) →
    ∃ v T, UnarySchedule (M:=M) T ∧ ∀ x, Pass T x → f x = v

theorem pullSchedule (p : N M) {T : M.obj} (ht : UnarySchedule (M:=M) T) :
    ∃ U, Schedule p U ∧ ∀ x y, Weave p x y → Pass U x → Pass T y := by
  let P := fun t => ∃ (j : N M) (x y : Real M), t = M.ordered j.v x.v ∧
    Weave p x y ∧ Test T j y
  have d : D (base M) P := by
    unfold P
    repeat' first | with_reducible apply weaveD | cat1
  obtain ⟨U,e⟩ := sep (bound M M.omega (M.power M.omega)) d
  have iffU (j) (x y) (a : Weave p x y) : Test U j x ↔ Test T j y := by
    rw [Test,e]
    constructor
    · rintro ⟨_,k,r,s,eq,h,g⟩
      obtain ⟨u,v⟩ := op_inj (M:=M) eq
      obtain rfl := N.ext u
      obtain rfl := Real.ext v
      rwa [packedUnique a h]
    · exact fun k => ⟨insidePair j.ok ((M.power_spec _ _).mpr x.sub),j,x,y,rfl,a,k⟩
  refine ⟨U,⟨?_,?_⟩,fun x y a b j => (iffU j x y a).mp (b j)⟩
  · intro j x k
    obtain ⟨y,a⟩ := interleave p x
    obtain ⟨n,l⟩ := ht.1 _ _ ((iffU j x y a).mp k)
    refine ⟨n,?_⟩
    intro r f
    obtain ⟨s,b⟩ := interleave p r
    exact (iffU _ _ _ b).mpr (l _ (prefixOut a b f))
  · intro j x n
    obtain ⟨y,a⟩ := interleave p x
    obtain ⟨m,u⟩ := prefixIn p n
    obtain ⟨s,k,l⟩ := ht.2 j y m
    obtain ⟨r,b⟩ := deinterleave p s
    exact ⟨r,u _ _ _ _ a b k,(iffU _ _ _ b).mpr l⟩

theorem reduceGraph {p : N M} {f : Real M → M.obj}
    (g : ∃ G, ∀ t, M.mem t G ↔ ∃ x : Real M, t = M.ordered x.v (f x))
    (inv : ∀ x y, Twin p x y → f x = f y) :
    ∃ F : Real M → M.obj,
      (∃ G, ∀ t, M.mem t G ↔ ∃ x : Real M, t = M.ordered x.v (F x)) ∧
      ∀ x y, Weave p x y → F y = f x := by
  obtain ⟨G,e⟩ := g
  let R := fun y t => ∃ x, Weave p x y ∧ M.mem (M.ordered x.v t) G
  let F := fun y => pick M.empty (R y)
  have d : V (base M) (fun a => F (view M a)) := by
    apply V.pick (r:=fun a => R (view M a)) (V.const _)
    unfold R
    repeat' first | with_reducible apply weaveD | cat1
  obtain ⟨H,h⟩ := replace (M.power M.omega) ((V.root M).ord d)
  refine ⟨F,⟨H,fun t => (h t).trans ?_⟩,?_⟩
  · constructor
    · rintro ⟨u,hu,q⟩
      let x : Real M := ⟨u,(M.power_spec _ _).mp hu⟩
      exact ⟨x,by change t = M.ordered x.v (F (view M x.v)) at q; rwa [view_eq] at q⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,(M.power_spec _ _).mpr x.sub,by rw [view_eq]⟩
  · intro x y a
    apply pick_spec (p:=R y) ⟨x,a,(e _).mpr ⟨x,rfl⟩⟩
    rintro t ⟨u,b,l⟩
    obtain ⟨v,k⟩ := (e _).mp l
    obtain ⟨r,s⟩ := op_inj (M:=M) k
    obtain rfl := Real.ext r
    exact s.trans (inv _ _ (twinIn b a (eqTail _)))

theorem singleToCharts {κ : M.obj} (law : SingleLaw M κ) : OrderedLaw M κ := by
  intro p f g index inv
  obtain ⟨F,graph,c⟩ := reduceGraph g inv
  obtain ⟨v,T,h,out⟩ := law F graph (fun y => by
    obtain ⟨x,a⟩ := deinterleave p y
    rw [c _ _ a]
    exact index x) (fun y s t => by
      obtain ⟨x,a⟩ := deinterleave p y
      obtain ⟨r,b⟩ := deinterleave p s
      rw [c _ _ a,c _ _ b]
      exact inv _ _ (twinIn a b t))
  obtain ⟨U,d,u⟩ := pullSchedule p h
  refine ⟨v,U,d,?_⟩
  intro x ne pass
  obtain ⟨y,a⟩ := interleave p x
  exact ne ((c _ _ a).symm.trans (out _ (u _ _ a pass)))

end IU631FO
