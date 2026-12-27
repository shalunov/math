import PartRules1795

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

variable (L : Rules c W N)
variable {F : Type} [Fintype F] [Zero F] {k : ℕ} {p : Fin k → ℕ × ℕ}
  {u₀ : Site W →₀ F} {l : Finset (Site W)}

def Holds (d : S.{u}) (l : Finset (Site W)) :=
  (∀ x ∈ d, ∃ i ∈ l, x.Equiv (rep i)) ∧ (∀ i ∈ l, rep i ∈ d)

theorem Holds.mem {d : S.{u}} (h : Holds d l) (x : Site W) :
    rep x ∈ d ↔ x ∈ l := by
  refine ⟨fun hx => ?_,h.2 x⟩
  obtain ⟨i,hi,e⟩ := h.1 _ hx
  exact (repInj e).symm ▸ hi

include L in
theorem getCount (h : Counted V (N.tick k) d) (sub : Normalize.sub d W) :
    ∃ l : Finset (Site W), l.card = k ∧ Holds d l := by
  classical
  obtain ⟨g,_,inj,sur⟩ := h
  have u (i : Fin k) := (inj.1.2 _ ((N.lt _ _).mpr i.isLt)).1
  choose a ha e using u
  let f (i : Fin k) := pt (sub _ (ha i))
  have fi : Function.Injective f := by
    intro i j b
    have q := (ptEq _ _).mp b
    have z := (PSet.Mem.congr_left (pairSet_congr (.refl _) q)).mp (e i)
    exact Fin.ext (tickEq (reverseInj inj z (e j)))
  refine ⟨Finset.univ.image f,by rw [Finset.card_image_of_injective _ fi]; simp,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,p⟩ := sur _ hx
    obtain ⟨i,l⟩ := (ticks L.down (N := N) (.refl (N.tick k))).mp hy
    exact ⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,
      (unique inj.1 ((shift l).mp p) (e i)).trans (repPt _).symm⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact (PSet.Mem.congr_left (repPt _)).mpr (ha i)

include L in
theorem putCount (l : Finset (Site W)) :
    ∃ d ∈ V, Holds d l ∧ Counted V (N.tick l.card) d := by
  let e := l.equivFin
  let a (i : Fin l.card) := rep (e.symm i).val
  obtain ⟨d,hd,_,_,r⟩ := rowSupport N c L.omega L.down L.inside
    (k := l.card) (fun i => a i.down) (fun _ => repMem _)
  have ha (i : Fin l.card) := (r _).mpr ⟨⟨i⟩,.refl (a i)⟩
  obtain ⟨g,hg,fn,z⟩ := clockGraph c L.omega L.down hd (N := N) (.refl _) a ha
  refine ⟨_,hd,⟨?_,?_⟩,g,hg,⟨fn,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,b⟩ := (r x).mp hx
    exact ⟨_,(e.symm i.down).property,b⟩
  · intro i hi
    simpa only [a,Equiv.symm_apply_apply] using ha (e ⟨i,hi⟩)
  · intro x _ y hy t ht u v
    obtain ⟨i,l⟩ := (ticks L.down (N := N) (.refl (N.tick _))).mp hy
    obtain ⟨j,b⟩ := (ticks L.down (N := N) (.refl (N.tick _))).mp ht
    have p := unique fn ((shift l).mp u) (z i)
    have q := unique fn ((shift b).mp v) (z j)
    have eq : i = j := e.symm.injective (Subtype.ext (repInj (p.symm.trans q)))
    subst j
    exact l.trans b.symm
  intro x hx
  obtain ⟨i,p⟩ := (r x).mp hx
  exact ⟨_,(N.lt _ _).mpr i.down.isLt,(PSet.Mem.congr_left (pairSet_congr (.refl _) p)).mpr
    (z i.down)⟩

end IU1795.Ordinary.Fourth
end
