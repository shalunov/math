import DedekindCuts1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Scalar
open IU1795.Ordinary.Size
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

variable {S₀ F₀ R₀ T₀ Z₀ δ₀ : S.{u}}

theorem readCut (q : RationalOrder V N Q) (u : Normalize.sub a O)
    (r : Rounded O Q a) : ∃ l, Lower N a l := by
  let s : Set ℝ := {x | ∃ t : ℚ, x = t ∧ rat N t ∈ a}
  have step (t : ℚ) : rat N t ∈ a ↔ ∃ b : ℚ, rat N b ∈ a ∧ (t:ℝ) < b := by
    rw [r.2.2 _ (ratIn N t)]
    constructor
    · rintro ⟨j,hj,v,w⟩
      obtain ⟨b,f⟩ := enumRat N hj
      exact ⟨b,(PSet.Mem.congr_left f).mp v,
        Rat.cast_lt.mpr ((q.read _ _ _ _ (.refl _) f).mp w)⟩
    rintro ⟨b,v,w⟩
    exact ⟨_,ratIn N b,v,(q.read _ _ _ _ (.refl _) (.refl _)).mpr (Rat.cast_lt.mp w)⟩
  obtain ⟨⟨i,hi,x⟩,⟨j,hj,y⟩,_⟩ := r
  obtain ⟨b,f⟩ := enumRat N hi
  obtain ⟨t,e⟩ := enumRat N hj
  have hne : s.Nonempty := ⟨_,b,rfl,(PSet.Mem.congr_left f).mp x⟩
  have bdd : BddAbove s := by
    refine ⟨t,?_⟩
    rintro _ ⟨p,rfl,w⟩
    exact le_of_not_gt (fun h => y ((PSet.Mem.congr_left e).mpr ((step _).mpr ⟨p,w,h⟩)))
  refine ⟨sSup s,u,fun p => ?_⟩
  rw [step]
  constructor
  · rintro ⟨z,h,w⟩
    exact w.trans_le (le_csSup bdd ⟨z,rfl,h⟩)
  intro h
  obtain ⟨_,⟨z,rfl,v⟩,w⟩ := exists_lt_of_lt_csSup hne h
  exact ⟨z,v,w⟩

structure Line (V : S.{u}) (N : Clock O) (X : S.{u}) where
  omega : O ∈ V
  inside : X ∈ V
  all : ∀ x ∈ V, x ∈ X ↔ ∃ l, Lower N x l
  val : S.{u} → ℝ
  reads : ∀ x ∈ X, Lower N x (val x)

theorem realLine (q : RationalOrder V N Q) (c : Frame V m) :
    ∃ X, Nonempty (Line V N X) := by
  classical
  obtain ⟨p,hp,sub⟩ := c.power q.omega
  obtain ⟨X,hX,t⟩ := separate c hp (Rounded O Q) (roundedD q.omega q.graph (var c))
  have all (x) (hx : x ∈ V) : x ∈ X ↔ ∃ l, Lower N x l := by
    rw [t,sub _ hx]
    exact ⟨fun ⟨u,r⟩ => readCut q (fun _ h => PSet.subset_iff.mp u h) r,
      fun ⟨_,w⟩ => ⟨PSet.subset_iff.mpr w.1,rounded q w⟩⟩
  have values (x) : ∃ l, x ∈ X → Lower N x l := by
    by_cases h : x ∈ X
    · obtain ⟨l,r⟩ := (all _ (c.down hX h)).mp h
      exact ⟨_,fun _ => r⟩
    exact ⟨0,fun u => (h u).elim⟩
  choose val read using values
  exact ⟨_,⟨⟨q.omega,hX,all,val,read⟩⟩⟩

theorem Line.eq (L : Line V N X) (ha : a ∈ X) (hb : b ∈ X) :
    a.Equiv b ↔ L.val a = L.val b := by
  constructor
  · intro e
    exact (L.reads _ ha).unique ⟨(L.reads _ ha).1,fun q =>
      (PSet.Mem.congr_right e).trans ((L.reads _ hb).2 q)⟩
  intro h
  exact (L.reads _ ha).eq (h.symm ▸ L.reads _ hb)

end IU1795.Ordinary.Scalar
end
