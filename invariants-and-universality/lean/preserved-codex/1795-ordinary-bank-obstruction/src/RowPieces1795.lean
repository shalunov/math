import PieceSeparation1795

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

variable {n S₀ F₀ A₀ Z₀ R₀ bank T t x₀ y₀ b a U₀ W W₀ E δ ν β h f F P₀ : S.{u}}
  {k : ℕ} {D₀ : DomainsOn V O Θ K}

variable {l : Digit.{u} k → S.{u}} {w d : S.{u}}

theorem finiteImage {I : Type u} (N : Clock O) (c : Frame V m) (ho : O ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) (hw : W ∈ V) (s : Finset I)
    (f : I → S.{u}) (hf : ∀ i ∈ s, f i ∈ W) :
    ∃ z ∈ V, Normalize.sub z W ∧ FiniteIn V O z ∧ (∀ x, x ∈ z ↔ ∃ i ∈ s, x.Equiv (f i)) := by
  classical
  let e := Fintype.equivFin s
  obtain ⟨z,hz,sub,fin,r⟩ := rowSupport N c ho down hw
    (fun i => f (e.symm i.down).val) (fun i => hf _ (e.symm i.down).property)
  refine ⟨_,hz,sub,fin,fun x => (r x).trans ?_⟩
  refine ⟨fun ⟨i,h⟩ => ⟨_,(e.symm i.down).property,h⟩,?_⟩
  rintro ⟨i,hi,h⟩
  exact ⟨⟨e ⟨i,hi⟩⟩,by simpa only [Equiv.symm_apply_apply]⟩

def AllowedOn (V n Θ S₀ F₀ T w : S.{u}) (l : Digit.{u} k → S.{u}) (s : Finset (Digit.{u} k)) :=
  ∃ d ∈ V, Normalize.sub d F₀ ∧ Piece V n Θ S₀ T w d ∧ ∀ i ∈ s, l i ∈ d

theorem partDown (u : Piece V n Θ S₀ T w d) (p : Normalize.sub t d) : Piece V n Θ S₀ T w t := by
  rcases u with h|⟨x,hx,y,hy,e,a,v⟩
  · exact .inl fun i hi j hj => h i (p _ hi) j (p _ hj)
  exact .inr ⟨x,hx,y,hy,e,a,fun i hi => v i (p _ hi)⟩

theorem realizePart (c : Frame V m) (ho : O ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) (hf : F₀ ∈ V)
    (u : RowFaces V N k Θ F₀ x₀ l) {s : Finset (Digit.{u} k)}
    (p : AllowedOn V (N.tick k) Θ S₀ F₀ T w l s) :
    ∃ d ∈ V, FiniteIn V O d ∧ Piece V (N.tick k) Θ S₀ T w d ∧
      ∀ x, x ∈ d ↔ ∃ i ∈ s, x.Equiv (l i) := by
  obtain ⟨a,ha,_,fin,q⟩ := finiteImage N c ho down hf s l (fun i _ => (u i).1)
  obtain ⟨d,_,_,v,r⟩ := p
  refine ⟨a,ha,fin,partDown v ?_,q⟩
  intro x hx
  obtain ⟨i,hi,e⟩ := (q x).mp hx
  exact (PSet.Mem.congr_left e).mpr (r i hi)

theorem singlePart (c : Frame V m) (hf : F₀ ∈ V)
    (u : RowFaces V N k Θ F₀ x₀ l) (i : Digit.{u} k) :
    AllowedOn V (N.tick k) Θ S₀ F₀ T w l {i} := by
  obtain ⟨d,h,r⟩ := separate c hf (fun x => x.Equiv (l i))
    ((var c).eq (con c (c.down hf (u i).1)))
  refine ⟨d,h,fun _ v => ((r _).mp v).1,.inl (fun _ a _ b =>
    ((r _).mp a).2.trans ((r _).mp b).2.symm),?_⟩
  intro j hj
  obtain rfl := Finset.mem_singleton.mp hj
  exact (r _).mpr ⟨(u _).1,.refl _⟩

theorem fullPart (c : Frame V m) (ho : O ∈ V) (down : ∀ n ∈ O, Normalize.sub n O)
    (sl : Slice V (N.tick k) Θ S₀ F₀) (hx : x₀ ∈ S₀)
    (u : RowFaces V N k Θ F₀ x₀ l) (hy : y₀ ∈ V) (edge : pairSet x₀ y₀ ∈ T)
    (unmarked : w ∉ y₀) : AllowedOn V (N.tick k) Θ S₀ F₀ T w l Finset.univ := by
  obtain ⟨s,hs,sub,_,q⟩ := rowSupport N c ho down sl.faces l (fun i => (u i).1)
  refine ⟨s,hs,sub,.inr ⟨_,hx,_,hy,edge,unmarked,?_⟩,
    fun i _ => (q _).mpr ⟨i,.refl _⟩⟩
  intro t ht
  obtain ⟨i,e⟩ := (q _).mp ht
  obtain ⟨b,hb,r,v⟩ := (u i).2
  exact ⟨_,(N.lt _ _).mpr i.down.isLt,b,hb,e.trans r,v⟩

end IU1795.Ordinary.Transport
end
