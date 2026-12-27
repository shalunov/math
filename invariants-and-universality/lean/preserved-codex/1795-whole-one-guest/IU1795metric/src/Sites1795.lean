import Prices1795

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
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

def samePoint (W : S.{u}) : Setoid {x : S.{u} // x ∈ W} where
  r a b := a.val.Equiv b.val
  iseqv := ⟨fun _ => .refl _, fun h => PSet.Equiv.symm h,fun h g => PSet.Equiv.trans h g⟩

def Site (W : S.{u}) := Quotient (samePoint W)

def pt {a : S.{u}} (h : a ∈ W) : Site W := Quotient.mk (samePoint W) ⟨a,h⟩

def rep (i : Site W) : S.{u} := (Quotient.out (s := samePoint W) i).val

theorem repMem (i : Site W) : rep i ∈ W := (Quotient.out (s := samePoint W) i).property

theorem ptRep (i : Site W) : pt (repMem i) = i := Quotient.out_eq (s := samePoint W) i

theorem ptEq (h : a ∈ W) (g : b ∈ W) : pt h = pt g ↔ a.Equiv b :=
  ⟨fun e => Quotient.exact (s := samePoint W) e,fun e => Quotient.sound (s := samePoint W) e⟩

theorem repPt (h : a ∈ W) : (rep (pt h)).Equiv a :=
  (ptEq _ h).mp (ptRep _)

theorem repInj {i j : Site W} (h : (rep i).Equiv (rep j)) : i = j :=
  (ptRep i).symm.trans (((ptEq (repMem i) (repMem j)).mpr h).trans (ptRep j))

variable {F : Type} [Fintype F] [Zero F]

theorem atRep (h : a ∈ W) (i : F) :
    Value N v (rep (pt h)) i ↔ Value N v a i := by
  have p (y : S.{u}) : pairSet (rep (pt h)) y ∈ v ↔ pairSet a y ∈ v :=
    PSet.Mem.congr_left (pairSet_congr (repPt h) (.refl y))
  simp only [Value,p]

def Reads (N : Clock O) (v : S.{u}) (x : Site W →₀ F) :=
  ∀ i, Value N v (rep i) (x i)

theorem readSparse (down : ∀ n ∈ O, Normalize.sub n O) (q : Vector V W N F v) :
    ∃ x : Site W →₀ F, Reads N v x := by
  classical
  choose a h using fun i : Site W => (q.atKey down (rep i)).exists
  obtain ⟨s,_,sub,fin,fn,nz⟩ := q
  obtain ⟨k,l,t,e⟩ := listSupport N down fin
  let I := Finset.univ.image fun i => pt (sub _ (t i))
  have p (i : Site W) (ne : a i ≠ 0) : i ∈ I := by
    have m := (typed fn (((valueIff fn nz).mp (h i)).resolve_left (fun z => ne z.1))).1
    obtain ⟨j,u⟩ := e _ m
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,((ptEq _ (repMem i)).mpr u.symm).trans (ptRep i)⟩
  exact ⟨Finsupp.onFinset I a p,fun i => h i⟩

theorem onSupport {x : Site W →₀ F}
    (c : Frame V m) (ho : O ∈ V) (q : Vector V W N F v)
    (r : Reads N v x) (u : a ∈ W) :
    pt u ∈ x.support ↔ ∃ y ∈ V, pairSet a y ∈ v := by
  have h := (atRep u _).mp (r _)
  rw [Finsupp.mem_support_iff]
  obtain ⟨_,_,_,_,fn,nz⟩ := q
  constructor
  · intro ne
    have e := ((valueIff fn nz).mp h).resolve_left (fun z => ne z.1)
    exact ⟨_,c.down ho (N.mem _),e⟩
  rintro ⟨y,_,e⟩ z
  rw [z] at h
  exact (h.resolve_right (fun p => p.1 rfl)).2 _ (typed fn e).2 e

end IU1795.Ordinary.Fourth
end
