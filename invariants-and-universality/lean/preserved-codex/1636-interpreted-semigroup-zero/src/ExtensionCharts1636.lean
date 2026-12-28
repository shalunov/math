import ExtensionRelations1636

/-! Total presentations of the elements of an interpreted set. A
Boolean-congruent rule on such a presentation descends to a set graph. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632 IU1633 IU1633.Names
open scoped Classical
variable {A I J : Type} [CompleteBooleanAlgebra A] (U : Ultra A)
    {X Y : Obj U} {r : I → Name A} {s : J → Name A}

structure Presents (U : Ultra A) (X : Obj U) (r : I → Name A) : Prop where
  typed : ∀ i, obj U (r i) ∈ X
  all : ∀ x ∈ X, ∃ i, obj U (r i) = x

theorem Presents.prod (h : Presents U X r) (k : Presents U Y s) :
    Presents U (product X Y) (fun z : I × J => pair (r z.1) (s z.2)) := by
  constructor
  · intro z
    rw [← opair_at,pair_iff]
    exact ⟨h.typed _,k.typed _⟩
  · intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := (prod_iff U _ _ _).mp hz
    obtain ⟨i,rfl⟩ := h.all _ ha
    obtain ⟨j,rfl⟩ := k.all _ hb
    exact ⟨(i,j),(opair_at U _ _).symm⟩

def listName (f : I → Name A) : Name A := .sup I f (fun _ => ⊤)
theorem list_mem (x : Name A) (f : I → Name A) :
    mem x (listName f) = ⨆ i, beq x (f i) := by simp only [listName,mem,idx,weight,item,top_inf_eq]

theorem make_graph (h : Presents U X r) (f : I → Name A)
    (ty : ∀ i, obj U (f i) ∈ Y) (he : ∀ i j, beq (r i) (r j) ≤ beq (f i) (f j)) :
    ∃ G, Arr G X Y ∧ ∀ i, Edge G (obj U (r i)) (obj U (f i)) := by
  let g := listName (fun i => pair (r i) (f i))
  obtain ⟨G,hG⟩ := separate U (Stable.inside g) (product X Y)
    (Q := fun z => z ∈ obj U g) (fun _ => Iff.rfl)
  have ht (i : I) : Edge G (obj U (r i)) (obj U (f i)) := by
    rw [Edge,hG,pair_iff,opair_at,mem_obj,list_mem]
    exact ⟨⟨h.typed _,ty _⟩,U.up (le_iSup_of_le i reflN) U.top⟩
  refine ⟨G,⟨fun z hz => ((hG z).mp hz).1,?_⟩,ht⟩
  intro x hx
  obtain ⟨i,rfl⟩ := h.all _ hx
  refine ⟨obj U (f i),⟨ty _,ht _⟩,fun y hy => ?_⟩
  obtain ⟨z,rfl⟩ := onto U y
  have hmem := ((hG _).mp hy.2).2
  rw [opair_at,mem_obj,list_mem] at hmem
  refine (eq_obj U).mpr (U.up (iSup_le fun j => ?_) hmem)
  rw [canonicalPair_beq_eq]
  exact transN inf_le_right (revN (inf_le_left.trans (he i j)))

def basis (U : Ultra A) (I : Type) : Obj U := obj U (check (roster I))

theorem present_bits (I : Type) : Presents U (power (basis U I)) (subset (E := I)) := by
  constructor
  · intro f
    rw [mem_power, basis,sub_obj,subset_typed];exact U.top
  intro z hz
  obtain ⟨x,rfl⟩ := onto U z
  rw [mem_power,basis,sub_obj] at hz
  exact ⟨bits x,(eq_obj U).mpr (U.up (revN (normalize le_rfl)) hz)⟩

abbrev NatIndex := NatKey.{0}
def naturals (U : Ultra A) := basis U NatIndex
def reals (U : Ultra A) := power (naturals U)
def R (U : Ultra A) (x : RealName A) := obj U (real x)

theorem real_chart : Presents U (reals U) real := by
  constructor
  · intro x
    exact (present_bits U NatIndex).typed _
  intro z hz
  obtain ⟨x,rfl⟩ := onto U z
  rw [reals,mem_power,naturals,basis,sub_obj] at hz
  exact ⟨stream x,(eq_obj U).mpr (U.up (revN (normalize_real le_rfl)) hz)⟩

theorem R_eq (x y : RealName A) : R U x = R U y ↔ U.holds (RealCount.coincide x y) := by
  rw [R,R,eq_obj]
  have e : beq (real x) (real y) = RealCount.coincide x y :=
    le_antisymm (RealCount.below.mpr (real_eq.mp le_rfl)) (real_eq.mpr (RealCount.below.mp le_rfl))
  rw [e]

def token (U : Ultra A) (i : I) := obj U (check (IU1632.Raw.label i))
theorem token_mem (i : I) : token U i ∈ basis U I :=
  U.up (entry_mem (check (roster I)) i) U.top

theorem read_bit (x : RealName A) (n : ℕ) :
    token U (ULift.up n : NatIndex) ∈ R U x ↔ U.holds (x n) := by
  change U.holds (bits (real x) (ULift.up n : NatIndex)) ↔ _
  rw [real,bits_subset]

end IU.Model1636.Extension
