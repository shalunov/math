import UnindexedHosts1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Weight
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary IU1795.Ordinary.Normalize
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
variable {F I T Z X U P Q E H a b i j t r f β τ : S.{u}} {N : Clock O}
variable {d : Raw.{u}}

theorem Raw.Sound.projected (g : d.Sound V) (c : Frame V m) (e : t.Equiv d.code) :
    (∀ a, Normalize.slot V [false,false] t a ↔ d.X.Equiv a) ∧
    (∀ a, Normalize.slot V [true,true,false] t a ↔ d.opens.Equiv a) ∧
    (∀ a, Normalize.slot V [false] t a ↔ (pairSet d.X d.e).Equiv a) ∧
    (∀ a, Normalize.slot V [true,false] t a ↔ (pairSet d.mul d.inv).Equiv a) := by
  have he := c.down g.carrier g.unit
  have x := c.pair g.carrier he
  have y := c.pair g.product g.inverse
  have z := c.pair g.topology g.modeIn
  have v := c.pair y z
  simp only [slotEq _ e,Raw.code,project _ x v,Bool.false_eq_true,↓reduceIte,
    project _ g.carrier he,project _ y z,project _ g.topology g.modeIn]
  exact ⟨fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩

def JoinsSet (a b : S.{u}) := ∀ x, x ∈ b ↔ ∃ y ∈ a, x ∈ y

theorem fstBelow {u v : S.{u}} (p : JoinsSet T u) (q : JoinsSet u v)
    (h : pairSet a b ∈ T) : a ∈ v := by
  have x : ({a} : S.{u}) ∈ pairSet a b := PSet.mem_pair.mpr (.inl (.refl _))
  exact (q _).mpr ⟨_,(p _).mpr ⟨_,h,x⟩,PSet.mem_singleton.mpr (.refl _)⟩

def partOf (V T x : S.{u}) :=
  ∃ t ∈ T, ∃ X ∈ V, Normalize.slot V [false,false] t X ∧ x ∈ X

structure Cover (V T Y : S.{u}) : Prop where
  inside : Y ∈ V
  exactPool : ∀ x, x ∈ Y ↔ partOf V T x

theorem Cover.bounds (q : Cover V T Y) (c : Frame V m) (ht : t ∈ T)
    (e : t.Equiv d.code) (g : d.Sound V) : Normalize.sub d.X Y :=
  fun _ hx => (q.exactPool _).mpr
    ⟨t,ht,_,g.carrier,((g.projected c e).1 _).mpr (.refl _),hx⟩

/-- Each of the two nested Kuratowski first projections costs two
unions. The fifth covers the points. Separation removes the other entries. -/
theorem carrierCover (c : Frame V m) (u : UnionClosure V) (a : Family V N K T) :
    ∃ Y, Cover V T Y := by
  obtain ⟨_,h₁,f₁⟩ := u _ a.codes
  obtain ⟨_,h₂,f₂⟩ := u _ h₁
  obtain ⟨_,h₃,f₃⟩ := u _ h₂
  obtain ⟨_,h₄,f₄⟩ := u _ h₃
  obtain ⟨_,h₅,f₅⟩ := u _ h₄
  obtain ⟨Y,hy,p⟩ := separate c h₅ (partOf V T) ((con c a.codes).some
    (((slotD c [false,false] (var c).wk (var c)).and ((var c).wk.wk.mem (var c))).existsV))
  refine ⟨Y,hy,fun x => (p x).trans ⟨And.right,fun b => ⟨?_,b⟩⟩⟩
  obtain ⟨t,ht,X,_,s,hx⟩ := b
  obtain ⟨d,e,g,_⟩ := a.members _ ht
  have code : d.code ∈ T := (PSet.Mem.congr_left e).mp ht
  have hc := fstBelow f₃ f₄ (fstBelow f₁ f₂ code)
  exact (f₅ _).mpr ⟨_,hc,(PSet.Mem.congr_right (((g.projected c e).1 _).mp s)).mpr hx⟩

end IU1795.Ordinary.Weight
end
