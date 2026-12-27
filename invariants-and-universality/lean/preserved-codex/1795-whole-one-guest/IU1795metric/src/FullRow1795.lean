import RowRestriction1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Fourth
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

variable {I Z r₀ T S₀ F₀ : S.{u}} {D₁ : DomainsOn V O Θ K}
  {k : ℕ} {l : Digit.{u} k → S.{u}}

variable (L : Rules c W N) {x₀ y₀ : S.{u}} {s₀ : Finset (Site W)}
variable {E : Digit.{u} k → Site W}
open scoped Classical

theorem rowLegal (law : L.good = Bundle O Θ V bank) (b : TableBank H C N Θ J I Z r₀ bank)
    (sl : Slice V (N.tick k) Θ S₀ F₀) (edge : pairSet (N.tick k) T ∈ bank)
    (hw : w ∈ O) (hx : x₀ ∈ S₀) (row : RowFaces V N k Θ F₀ x₀ l)
    (shape : ∀ i, (rep (E i)).Equiv (cell (N.tick k) (l i) w))
    (ty : pairSet x₀ y₀ ∈ T) (unmark : w ∉ y₀) : allowed L (Finset.univ.image E) := by
  have fn := (b.missed _ _ edge _ _ sl).1
  obtain ⟨d,hd,subF,part,inc⟩ := fullPart c L.omega L.down sl hx row
    (c.down C.reals (typed fn ty).2) ty unmark
  obtain ⟨q,hq,r,_⟩ := putCount L (Finset.univ.image E)
  refine ⟨_,N.mem k,q,hq,?_,r.2⟩
  rw [law]
  refine ⟨_,c.down b.candidates.tables (typed b.fn edge).2,edge,_,sl.sites,_,sl.faces,
    ⟨sl.site,fun _ _ => sl.face _⟩,_,hw,d,hd,subF,part,?_⟩
  intro z hz
  obtain ⟨a,ha,v⟩ := r.1 _ hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  exact ⟨_,inc i (Finset.mem_univ _),v.trans (shape i)⟩

variable {F : Type} [AddCommGroup F] [DecidableEq F] [One F]

theorem rowMass (unit : (1 : AddGroupNorm F) 1 = 1) (hk : 0 < k)
    (law : L.good = Bundle O Θ V bank) (b : TableBank H C N Θ J I Z r₀ bank)
    (sl : Slice V (N.tick k) Θ S₀ F₀) (edge : pairSet (N.tick k) T ∈ bank)
    (hw : w ∈ O) (hx : x₀ ∈ S₀) (row : RowFaces V N k Θ F₀ x₀ l)
    (shape : ∀ i, (rep (E i)).Equiv (cell (N.tick k) (l i) w))
    (ty : pairSet x₀ y₀ ∈ T) :
    mass L (∑ i ∈ Finset.univ.image E, Finsupp.single i (1 : F)) =
      rowLength (1 : AddGroupNorm F) 4 V (N.tick k) Θ S₀ F₀ T w l := by
  have inj : Function.Injective E := by
    intro i j h
    have a := shape i
    rw [h] at a
    exact digitEq row (cellEq (a.symm.trans (shape j))).2.1
  have size : (Finset.univ.image E).card = k := by
    rw [Finset.card_image_of_injective _ inj]
    simp [Digit]
  have rateEq (x) (hx : x ∈ Finset.univ.image E) :
      rate L x = (k:ℝ) ^ (-(1/2:ℝ)) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [rate,degreeAt L law (shape i)]
    rfl
  have fn := (b.missed _ _ edge _ _ sl).1
  have v := rowLength_eq (w := w) (1 : AddGroupNorm F) unit (by norm_num : (2:ℝ) < 4)
    c L.omega L.down hk sl hx row fn (c.down C.reals (typed fn ty).2) ty
  by_cases h : w ∈ y₀
  · rw [v.1 h]
    exact IU179.Packing.marked_length (allowed L) (rate L) 4 _ (allowedOne L) (by norm_num)
      unit hk size rateEq (fun _ => restrictRow L law b sl edge hx row shape ty h)
  rw [v.2 h]
  exact IU179.Packing.unmarked_length (allowed L) (rate L) 4 _ (by norm_num) unit hk size rateEq
    (rowLegal L law b sl edge hw hx row shape ty h)

end IU1795.Ordinary.Fourth
end
