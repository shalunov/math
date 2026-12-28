import ExtensionQuantifiers1636

/-! Set constructors and arbitrary definable separation over the
interpreted membership structure. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)
    {p : A} {x y z : Name A}

theorem Stable.any {I : Sort _} {f : I → Name A → A} (h : ∀ i, Stable (f i)) :
    Stable (fun x => ⨆ i, f i x) := by
  intro x y
  rw [inf_iSup_eq]
  exact iSup_le fun i => le_iSup_of_le i (h i x y)
theorem Stable.all {I : Sort _} {f : I → Name A → A} (h : ∀ i, Stable (f i)) :
    Stable (fun x => ⨅ i, f i x) :=
  fun _ _ => le_iInf fun i => (h i).move inf_le_left (inf_le_right.trans (iInf_le _ i))
theorem Stable.and {f g : Name A → A} (h : Stable f) (k : Stable g) :
    Stable (fun x => f x ⊓ g x) := predicate_inf h k
theorem Stable.not {f : Name A → A} (h : Stable f) : Stable (fun x => (f x)ᶜ) :=
  predicate_compl h

def restrictSet (X : Name A) (f : Name A → A) :=
  X.indicator (fun i => X.weight i ⊓ f (X.item i))

theorem restrict_eq {f : Name A → A} (h : Stable f) (X z : Name A) :
    mem z (restrictSet X f) = mem z X ⊓ f z := by
  change (⨆ i, X.weight i ⊓ f (X.item i) ⊓ beq z (X.item i)) = _
  rw [mem,iSup_inf_eq]
  refine le_antisymm (iSup_mono fun i => ?_) (iSup_mono fun i => ?_)
  · exact le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
      (h.move (revN inf_le_right) (inf_le_left.trans inf_le_right))
  · exact le_inf (le_inf (inf_le_left.trans inf_le_left)
      (h.move (inf_le_left.trans inf_le_right) inf_le_right)) (inf_le_left.trans inf_le_right)

theorem separate {f : Name A → A} (h : Stable f) (X : Obj U) {Q : Obj U → Prop}
    (e : ∀ x, Q (obj U x) ↔ U.holds (f x)) :
    ∃ C : Obj U, ∀ z, z ∈ C ↔ z ∈ X ∧ Q z := by
  obtain ⟨a,rfl⟩ := onto U X
  refine ⟨obj U (restrictSet a f),fun z => ?_⟩
  obtain ⟨x,rfl⟩ := onto U z
  rw [mem_obj,restrict_eq h,both,mem_obj,e]

def null := obj U empty
theorem not_null (a : Obj U) : a ∉ null U := by
  obtain ⟨x,rfl⟩ := onto U a
  rw [null,mem_obj,mem]
  simpa only [empty,idx,iSup_of_empty] using! U.bot

def adj {U : Ultra A} (a b : Obj U) : Obj U :=
  obj U (insertTop (onto U a).choose (onto U b).choose)

theorem adj_at (x y : Name A) : adj (obj U x) (obj U y) = obj U (insertTop x y) := by
  apply (eq_obj U).mpr
  have h := (eq_obj U).mp (onto U (obj U x)).choose_spec
  have k := (eq_obj U).mp (onto U (obj U y)).choose_spec
  exact U.up (insertTop_congr inf_le_left inf_le_right) (U.meet h k)

theorem mem_adj (a b z : Obj U) : z ∈ adj a b ↔ z = a ∨ z ∈ b := by
  obtain ⟨x,rfl⟩ := onto U a
  obtain ⟨y,rfl⟩ := onto U b
  obtain ⟨w,rfl⟩ := onto U z
  rw [adj_at,mem_obj,mem_insertTop,either,eq_obj,mem_obj]

def opair {U : Ultra A} (a b : Obj U) : Obj U :=
  adj (adj a (null U)) (adj (adj a (adj b (null U))) (null U))

theorem opair_at (x y : Name A) : opair (obj U x) (obj U y) = obj U (pair x y) := by
  simp only [opair,null,adj_at,pair]

theorem opair_eq {a b c d : Obj U} : opair a b = opair c d ↔ a = c ∧ b = d := by
  obtain ⟨x,rfl⟩ := onto U a
  obtain ⟨y,rfl⟩ := onto U b
  obtain ⟨z,rfl⟩ := onto U c
  obtain ⟨w,rfl⟩ := onto U d
  rw [opair_at,opair_at,eq_obj,canonicalPair_beq_eq,both,eq_obj,eq_obj]

def powerName (X : Name A) : Name A :=
  .sup (X.idx → A) (fun w => X.indicator (fun i => X.weight i ⊓ w i)) (fun _ => ⊤)

theorem power_at (X Y : Name A) : mem Y (powerName X) = sub Y X := by
  apply le_antisymm
  · refine iSup_le fun w => ?_
    have h : sub ((powerName X).item w) X = ⊤ := top_unique
      (le_iInf fun i => le_himp_iff.mpr (inf_le_right.trans (inf_le_left.trans (entry_mem X i))))
    refine le_iInf fun i => le_himp_iff.mpr ?_
    have ht := sub_apply (subN (inf_le_right : (powerName X).weight w ⊓
        beq Y ((powerName X).item w) ≤ _)) i
    exact ht.trans ((top_inf_eq _).ge.trans (mem_congr_set h.ge))
  · exact le_iSup_of_le (fun i => mem (X.item i) Y) (le_inf le_top (normalize_subset le_rfl))

def power {U : Ultra A} (a : Obj U) := obj U (powerName (onto U a).choose)

theorem mem_power (a b : Obj U) : b ∈ power a ↔ Sub b a := by
  obtain ⟨y,rfl⟩ := onto U b
  rw [power,mem_obj,power_at,← sub_obj,(onto U a).choose_spec]

theorem power_obj (x : Name A) : power (obj U x) = obj U (powerName x) := by
  refine ext U fun b => ?_
  obtain ⟨y,rfl⟩ := onto U b
  rw [mem_power,sub_obj,mem_obj,power_at]

def unionName (X : Name A) : Name A :=
  .sup (Σ i, (X.item i).idx) (fun j => (X.item j.1).item j.2)
    (fun j => X.weight j.1 ⊓ (X.item j.1).weight j.2)

theorem union_set (a : Obj U) :
    ∃ b : Obj U, ∀ z, z ∈ b ↔ ∃ x ∈ a, z ∈ x := by
  obtain ⟨x,rfl⟩ := onto U a
  refine ⟨obj U (unionName x),fun t => ?_⟩
  obtain ⟨z,rfl⟩ := onto U t
  rw [mem_obj,exists_mem U x (Stable.has z) (Q := fun b => obj U z ∈ b) (fun _ => Iff.rfl)]
  simp only [mem,unionName,idx,weight,item,iSup_sigma,inf_iSup_eq,inf_assoc]

end IU.Model1636.Extension
