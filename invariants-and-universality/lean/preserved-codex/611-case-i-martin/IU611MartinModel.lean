import IU611ObstructionAnalysis
import IU823WordsFO

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}

/-- The public computation theory asks for a reduct of the same structure. -/
def machine (M : Sets.{u}) [Z : ZF M] : IU823FO.Model.{u} :=
  { toSets := M
    ext := Z.ext
    empty_spec := Z.empty_spec
    pair_spec := Z.pair_spec
    union_spec := Z.union_spec
    power_spec := Z.power_spec
    infinity := Z.infinity
    foundation := Z.foundation
    separation := Z.separation
    replacement := Z.replacement }

abbrev Tape (M : Sets.{u}) [ZF M] := IU823FO.Real (machine M)
abbrev Num (M : Sets.{u}) [ZF M] := IU823FO.N (machine M)

def ctx (E : Context M α) : IU823FO.Ctx (machine M) α := ⟨E.V,E.constant⟩

omit z in
theorem listEnv (l : List (α → M.obj)) (h : ∀ t ∈ l, E.V t) :
    ∃ s : Nat → α → M.obj, (∀ i, E.V (s i)) ∧ ∀ t ∈ l, ∃ i, s i = t := by
  induction l with
  | nil => exact ⟨fun _ _ => M.empty,fun _ => E.constant _,by simp⟩
  | cons t l ih =>
    obtain ⟨s,hs,vs⟩ := ih (fun x e => h _ (List.mem_cons_of_mem t e))
    refine ⟨push t s,?_,?_⟩
    · rintro (_|i)
      · exact h t (by simp)
      exact hs _
    intro x k
    rcases List.mem_cons.mp k with rfl|e
    · exact ⟨0,rfl⟩
    obtain ⟨i,hi⟩ := vs x e
    exact ⟨i+1,hi⟩

theorem translate {P : α → Prop} (h : IU823FO.D (ctx E) P) : D E P := by
  obtain ⟨l,h,d⟩ := h
  obtain ⟨s,k,w⟩ := listEnv (E:=E) l h
  obtain ⟨p,t⟩ := d id s w
  exact ⟨_,fun x i => s i x,k,t⟩

theorem read_eq (h : GraphOn M f a) (hx : M.mem x a) :
    IU823FO.read (machine M) f x = M.app f x :=
  IU823FO.pick_spec (h.2 _ hx) (fun _ l => (IU611.val h l).2)

theorem graphOfMap (h : Baire M x) :
    IU823FO.Graph (IU823FO.val (machine M) x) x := by
  have e (i : Num M) : (IU823FO.val (machine M) x i).v = M.app x i.v := by
    unfold IU823FO.val
    rw [read_eq (graph h) i.ok]
    exact congrArg IU823FO.N.v (IU823FO.asN_v (M:=machine M) ⟨_,(h.2 _ i.ok).1⟩)
  intro t
  constructor
  · intro ht
    obtain ⟨i,hi,rfl⟩ := h.1 t ht
    refine ⟨⟨i,hi⟩,?_⟩
    rw [e]
    rfl
  rintro ⟨i,rfl⟩
  rw [e]
  exact (h.2 _ i.ok).2

theorem mapOfGraph {g : IU823FO.Fn (machine M)} (h : IU823FO.Graph g x) :
    Baire M x := by
  have atG (i : Num M) : M.atPair x i.v (g i).v := (h _).mpr ⟨_,rfl⟩
  have eq (i : Num M) : M.app x i.v = (g i).v := by
    refine z.application _ _ _ (atG i) ?_
    intro y hy
    obtain ⟨j,t⟩ := (h _).mp hy
    obtain ⟨a,b⟩ := orderedEq.mp t
    obtain rfl := IU823FO.N.ext a
    exact b
  constructor
  · intro t ht
    obtain ⟨i,rfl⟩ := (h _).mp ht
    exact ⟨_,i.ok,congrArg (M.ordered i.v) (eq i).symm⟩
  intro i hi
  let j : Num M := ⟨i,hi⟩
  change M.mem (M.app x j.v) M.omega ∧ M.atPair x j.v (M.app x j.v)
  rw [eq]
  exact ⟨(g j).ok,atG _⟩

def real (M : Sets.{u}) [ZF M] (x : M.obj) : Tape M :=
  IU823FO.tape (IU823FO.val (machine M) x)

theorem represents (r : Tape M) : ∃ x, Baire M x ∧ real M x = r := by
  have h := IU823FO.bitIn r
  refine ⟨_,mapOfGraph h.graph,?_⟩
  unfold real
  rw [h.graph.fun_eq]
  exact IU823FO.Real.by_bit fun i => (h.bit_tape i).trans (IU823FO.bit_bool _ _)

def Deg (M : Sets.{u}) [ZF M] (x d : M.obj) := d = IU823FO.degree (real M x)
def Le (M : Sets.{u}) [ZF M] (x y : M.obj) := IU823FO.TLe (real M x) (real M y)

theorem degD {a b : α → M.obj} (ha : E.V a) (hb : E.V b) :
    D E (fun i => Deg M (a i) (b i)) :=
  translate ((IU823FO.V.var hb).eq (IU823FO.V.degree (IU823FO.FnV.rd (IU823FO.V.var ha)).tape))

theorem leD {a b : α → M.obj} (ha : E.V a) (hb : E.V b) :
    D E (fun i => Le M (a i) (b i)) :=
  translate (IU823FO.D.TLe (IU823FO.FnV.rd (IU823FO.V.var ha)).tape
    (IU823FO.FnV.rd (IU823FO.V.var hb)).tape)

end IU611.Martin
