import DecoderConjugacy1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {D E f A₀ a : S.{u}}

def Padded (D f A₀ a x y : S.{u}) :=
  (∃ z ∈ D, pairSet z x ∈ f ∧ pairSet z y ∈ A₀) ∨
    (y.Equiv a ∧ ¬∃ z ∈ D, pairSet z x ∈ f)

theorem extendTable (c : Frame V m) (hd : D ∈ V) (he : E ∈ V) (hr : Rl ∈ V)
    (hf : f ∈ V) (inj : Injection D E f) (ht : A₀ ∈ V) (fn : SetFunction D Rl A₀)
    (ha : a ∈ Rl) :
    ∃ T ∈ V, Graph E Rl T (Padded D f A₀ a) ∧
      ∀ z ∈ D, ∀ x, pairSet z x ∈ f → ∀ y ∈ Rl, pairSet x y ∈ T ↔ pairSet z y ∈ A₀ := by
  have d : Relation c (Padded D f A₀ a) := fun x y =>
    ((con c hd).some (((con c hf).edge (var c) x.wk).and
      ((con c ht).edge (var c) y.wk))).or ((y.eq (con c (c.down hr ha))).and
        ((con c hd).some ((con c hf).edge (var c) x.wk)).neg)
  have read (z) (hz : z ∈ D) (x) (h : pairSet z x ∈ f) (y) :
      Padded D f A₀ a x y ↔ pairSet z y ∈ A₀ := by
    refine ⟨?_,fun u => .inl ⟨_,hz,h,u⟩⟩
    rintro (⟨_,_,e,g⟩ | ⟨_,bad⟩)
    · exact (shift (reverseInj inj e h)).mp g
    exact (bad ⟨_,hz,h⟩).elim
  have maps : MapsTo E Rl (Padded D f A₀ a) := by
    intro x _
    by_cases inRange : ∃ z ∈ D, pairSet z x ∈ f
    · obtain ⟨z,hz,h⟩ := inRange
      simpa only [read z hz x h] using fn.2 z hz
    have empty (y) : Padded D f A₀ a x y ↔ y.Equiv a :=
      ⟨fun q => q.elim (fun ⟨_,hz,e,_⟩ => (inRange ⟨_,hz,e⟩).elim) And.left,
        fun q => .inr ⟨q,inRange⟩⟩
    simp only [empty]
    exact ⟨⟨a,ha,.refl _⟩,fun _ _ _ _ u v => u.trans v.symm⟩
  obtain ⟨T,hT,g⟩ := d.graph he hr maps
  exact ⟨T,hT,g,fun z hz x h y hy => (g.2 _ (typed inj.1 h).2 _ hy).trans (read z hz x h y)⟩

def Linked (V n Θ K F₀ F x a : S.{u}) :=
  ∀ i ∈ n, ∃ t ∈ F₀, Deletion V n Θ x i t ∧ ∃ b ∈ K, pairSet t b ∈ F ∧ pairSet i b ∈ a

def Runs (H : Hosts V) (C : Coding V O K Rl) (N : Clock O)
    (n Θ S₀ F₀ h T F : S.{u}) :=
  ∀ x ∈ S₀, ∃ a ∈ V, SetFunction n K a ∧ ∃ y ∈ Rl, pairSet x y ∈ T ∧
    Linked V n Θ K F₀ F x a ∧ Output H C N n h a y

def Missed (H : Hosts V) (C : Coding V O K Rl) (N : Clock O)
    (n Θ S₀ F₀ J T : S.{u}) :=
  SetFunction S₀ Rl T ∧ ¬∃ h ∈ J, ∃ F ∈ V, SetFunction F₀ K F ∧ Runs H C N n Θ S₀ F₀ h T F

end IU1795.Ordinary.Transport
end
