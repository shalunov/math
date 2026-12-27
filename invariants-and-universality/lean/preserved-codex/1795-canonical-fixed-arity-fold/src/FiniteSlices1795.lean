import OneArityImages1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Canonical
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

/-- Exact domain of a face. No coordinates outside n are permitted. -/
def Deleted (n i d : S.{u}) :=
  (∀ j ∈ d, j ∈ n ∧ ¬j.Equiv i) ∧ (∀ j ∈ n, ¬j.Equiv i → j ∈ d)

def FaceAt (V Θ n t : S.{u}) :=
  ∃ i ∈ n, ∃ f ∈ V, t.Equiv (pairSet i f) ∧ ∃ d ∈ V, Deleted n i d ∧ SetFunction d Θ f

theorem deletedD (a : T c R x) (b : T c R y) (d : T c R z) :
    D c R (fun t => Deleted (x t) (y t) (z t)) :=
  (d.all (((var c).mem a.wk).and ((var c).eq b.wk).neg)).and
    (a.all (((var c).eq b.wk).neg.imp ((var c).mem d.wk)))

theorem faceD (c : Frame V m) (ht : Θ ∈ V) : Relation c (FaceAt V Θ) :=
  fun a b => a.some (((b.wk.wk.eq ((var c).wk.pair (var c))).and
    ((deletedD a.wk.wk.wk (var c).wk.wk (var c)).and
      (functionD (var c) (con c ht) (var c).wk)).existsV).existsV)

theorem deleteOne (c : Frame V m) {n i : S.{u}} (hn : n ∈ V) (hi : i ∈ n) :
    ∃ d ∈ V, Deleted n i d := by
  obtain ⟨d,hd,h⟩ := separate c hn (fun j => ¬j.Equiv i)
    ((var c).eq (con c (c.down hn hi))).neg
  exact ⟨_,hd,fun _ u => (h _).mp u,fun _ u v => (h _).mpr ⟨u,v⟩⟩

theorem deletedIff {n i d : S.{u}} (h : Deleted n i d) (j : S.{u}) :
    j ∈ d ↔ j ∈ n ∧ ¬j.Equiv i :=
  ⟨h.1 j,fun p => h.2 j p.1 p.2⟩

theorem facePair {n i f : S.{u}} :
    FaceAt V Θ n (pairSet i f) ↔ i ∈ n ∧ f ∈ V ∧
      ∃ d ∈ V, Deleted n i d ∧ SetFunction d Θ f := by
  constructor
  · rintro ⟨j,hj,g,hg,e,d,hd,a,b⟩
    obtain ⟨u,v⟩ := groundPair_inj e
    refine ⟨(PSet.Mem.congr_left u).mpr hj,(PSet.Mem.congr_left v).mpr hg,
      d,hd,⟨?_,?_⟩,by simpa only [SetFunction,PSet.Mem.congr_right v]⟩
    · exact fun k h => ⟨(a.1 k h).1,fun w => (a.1 k h).2 (w.trans u)⟩
    exact fun k h w => a.2 k h (fun t => w (t.trans u.symm))
  exact fun ⟨hi,hf,q⟩ => ⟨_,hi,_,hf,.refl _,q⟩

structure Bounds (V O Y : S.{u}) where
  rect : S.{u}
  allGraphs : S.{u}
  rectIn : rect ∈ V
  graphsIn : allGraphs ∈ V
  product : rectangle O Y rect
  power : FullSubsets V rect allGraphs

theorem bounds (c : Frame V m) (ho : O ∈ V) (hy : Y ∈ V) : Nonempty (Bounds V O Y) := by
  obtain ⟨r,hr,p⟩ := c.prod ho hy
  obtain ⟨b,hb,q⟩ := c.power hr
  exact ⟨r,b,hr,hb,p,q⟩

theorem Bounds.contains (b : Bounds V O Y) {n f : S.{u}} (h : Normalize.sub n O)
    (hf : f ∈ V) (s : SetFunction n Y f) : f ∈ b.allGraphs :=
  (b.power _ hf).mpr (graphBound s h (fun _ u => u) b.product)

end IU1795.Ordinary.Canonical
end
