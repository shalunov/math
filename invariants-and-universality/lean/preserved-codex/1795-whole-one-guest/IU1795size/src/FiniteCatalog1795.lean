import GroundCatalog1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}}

def Listed {α : Type u} (l : List α) (f : α → S.{u}) (s : S.{u}) :=
  ∀ z, z ∈ s ↔ ∃ i ∈ l, z.Equiv (f i)

theorem listClub (C : Catalog.{u}) :
    ∀ᶠ M in club, ∀ l : List C.Ix, (∀ i ∈ l, Has M i) →
      Has M l ∧ Listed l (fun i => old M (C.body i)) (old M ((lists C).body l)) := by
  have step : ∀ᶠ M in club, ∀ i : C.Ix, Has M i → ∀ l : List C.Ix, Has M l →
      Has M (i::l) := by
    apply diagonalS
    intro i
    apply diagonalS
    intro l
    exact has _
  have all : ∀ᶠ M in club, ∀ n : ℕ, ∀ i : Digit.{u} n, Has M i :=
    smallEach _ fun n => each _ fun _ => has _
  filter_upwards [step,all,has ([] : List C.Ix)] with M t a nil l h
  constructor
  · induction l with
    | nil => exact nil
    | cons i l ih =>
      exact t _ (h _ (List.mem_cons_self ..)) _ (ih fun j u => h _ (List.mem_cons_of_mem _ u))
  intro z
  change z ∈ old M (.mk (Digit.{u} l.length) (fun i => C.body (l.get i.down))) ↔ _
  rw [old_mem]
  constructor
  · rintro ⟨i,_,u⟩
    exact ⟨_,List.get_mem _ _,u⟩
  rintro ⟨i,hi,u⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
  exact ⟨⟨j⟩,a _ _,u⟩

def FiniteRows (s : S.{u}) :=
  ∃ k : ℕ, ∃ l : Fin k → S.{u}, (∀ i, l i ∈ s) ∧ ∀ x ∈ s, ∃ i, x.Equiv (l i)

def ListLaw (C : Catalog.{u}) (M : Hull.{u}) :=
  ∀ s, FiniteRows s → (∀ x ∈ s, C.rep M x) → (lists C).rep M s

theorem listLaw (C : Catalog.{u}) : ∀ᶠ M in club, ListLaw C M := by
  filter_upwards [listClub C] with M t s fin h
  obtain ⟨k,l,v,w⟩ := fin
  choose i hi e using fun j => h _ (v j)
  have mem (x) : x ∈ List.ofFn i ↔ ∃ j, i j = x := List.mem_ofFn
  obtain ⟨u,b⟩ := t (List.ofFn i) (fun x hx => by
    obtain ⟨j,rfl⟩ := (mem x).mp hx
    exact hi j)
  refine ⟨_,u,PSet.Mem.ext fun z => ?_⟩
  rw [b]
  constructor
  · intro hz
    obtain ⟨j,r⟩ := w _ hz
    exact ⟨_,(mem _).mpr ⟨j,rfl⟩,r.trans (e j)⟩
  rintro ⟨x,hx,p⟩
  obtain ⟨j,rfl⟩ := (mem x).mp hx
  exact (PSet.Mem.congr_left (p.trans (e j).symm)).mpr (v j)

end IU1795.Ordinary.Size
end
