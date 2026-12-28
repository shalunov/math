import ExtensionSchemas1636

/-! Internal foundation by induction on W-names, and the least
inductive set. External well-foundedness is not required. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

def common (X y : Name A) : A := ⨆ z : Name A, mem z y ⊓ mem z X

theorem common_stable (X : Name A) : Stable (common X) :=
  Stable.any (f := fun z y => mem z y ⊓ mem z X) fun _ => (Stable.has _).and (Stable.const _)

theorem foundation_bound (X y : Name A) :
    mem y X ≤ ⨆ z : Name A, mem z X ⊓ (common X z)ᶜ := by
  induction y with
  | sup I v w ih =>
    let Y := Name.sup I v w
    refine IU1645.Pad.split (common X Y) ?_ (le_iSup_of_le Y le_rfl)
    refine inf_le_right.trans ?_
    rw [common,bExists Y (Stable.inside X)]
    exact iSup_le fun i => inf_le_right.trans (ih i)

theorem foundation (a : Obj U) (h : ∃ b, b ∈ a) :
    ∃ y ∈ a, ∀ z ∈ y, z ∉ a := by
  obtain ⟨X,rfl⟩ := onto U a
  obtain ⟨b,hb⟩ := h
  obtain ⟨y,rfl⟩ := onto U b
  obtain ⟨z,hz⟩ := (witness U ((Stable.inside X).and (common_stable X).not)).mp
    (U.up (foundation_bound X y) hb)
  obtain ⟨h1,h2⟩ := (both U).mp hz
  refine ⟨obj U z,h1,fun c hc hd => ?_⟩
  obtain ⟨t,rfl⟩ := onto U c
  exact (U.neg _).mp h2 (U.up (le_iSup _ t) (U.meet hc hd))

def vn : ℕ → Name A
  | 0 => empty
  | n+1 => insertTop (vn n) (vn n)
def omega (U : Ultra A) := obj U (listName vn)
def Inductive {U : Ultra A} (X : Obj U) := null U ∈ X ∧ ∀ y ∈ X, adj y y ∈ X

theorem inductive_iff (X : Name A) :
    Inductive (obj U X) ↔ U.holds (mem empty X ⊓
      ⨅ y : Name A, mem y X ⇨ mem (insertTop y y) X) := by
  rw [Inductive,both,null,mem_obj]
  refine and_congr Iff.rfl (all_iff U ((Stable.inside X).imp ?_) ?_)
  · exact fun _ _ => member (insertTop_congr inf_le_left inf_le_left) inf_le_right
  · intro x;rw [mem_obj,adj_at,mem_obj,implies]

theorem infinity : Inductive (omega U) := by
  refine ⟨U.up (le_iSup_of_le (0 : ℕ) (le_inf le_top reflN)) U.top,?_⟩
  intro b hb
  obtain ⟨x,rfl⟩ := onto U b
  rw [adj_at,omega,mem_obj,list_mem]
  rw [omega,mem_obj,list_mem] at hb
  exact U.up (iSup_le fun i => le_iSup_of_le (i+1) (insertTop_congr le_rfl le_rfl)) hb

theorem least_inductive {X : Obj U} (h : Inductive X) : Sub (omega U) X := by
  obtain ⟨Y,rfl⟩ := onto U X
  let p := mem empty Y ⊓ ⨅ y : Name A, mem y Y ⇨ mem (insertTop y y) Y
  have hp : U.holds p := (inductive_iff U Y).mp h
  have hi (n : ℕ) : p ≤ mem (vn n) Y := by
    induction n with
    | zero => exact inf_le_left
    | succ n ih =>
      exact (le_inf (inf_le_right.trans (iInf_le _ (vn n))) ih).trans himp_inf_le
  exact (sub_obj U _ _).mpr (U.up (le_iInf fun i => le_himp_iff.mpr (inf_le_left.trans (hi i))) hp)

end IU.Model1636.Extension
