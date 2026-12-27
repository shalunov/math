import PresentationBounds1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Normalize
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Rl J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
variable {h a b i j s t v w U P Q : S.{u}} {d : Row.{u}} {H : Hosts V}

variable {N : Clock O} {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]

theorem hostAlternative (c : Frame V m) (C : Coding V O K Rl) (ord : PresentedOrdinal K ι)
    (g : d.Laws V K) (u : Allowed V N d) (p : Reads H h d) :
    H.separating C h d.e ∨ H.uniform K h d.e := by
  rcases u with ⟨_,_,a⟩ | n
  · exact Or.inl (p.separating c C ord g a)
  exact Or.inr (p.uniform c g n)

theorem moveAlternative (C : Coding V O K Rl) (e : a.Equiv b)
    (u : H.separating C h a ∨ H.uniform K h a) :
    H.separating C h b ∨ H.uniform K h b := by
  have tr (j) : H.basic h j a ↔ H.basic h j b :=
    PSet.Mem.congr_left (pairSet_congr (.refl _) e)
  rcases u with ⟨s,hs,p,q⟩ | n
  · left
    refine ⟨s,hs,fun i hi => ?_,q⟩
    obtain ⟨_,x,y,z⟩ := p _ hi
    exact ⟨_,x,y,(tr _).mp z⟩
  right
  intro j hj w
  obtain ⟨_,x,y,z⟩ := n j hj ((tr j).mpr w)
  exact ⟨_,x,(tr _).mp y,z⟩

/-- Readback has no assumptions about alternative witnesses at the
chosen representative of a tuple. The roster provides one per index. -/
structure Normalized (C : Coding V O K Rl) (J L Y : S.{u}) (H : Hosts V) : Prop where
  diagram : ExactDiagram J K L Y H
  range : ∃ W, Listed V K J L W Y ∧ ∀ t, t ∈ W ↔ ∃ h ∈ J, pairSet h t ∈ L
  identities : ∃ f ∈ V, Members J K f (fun a i => ∃ e ∈ H.pool, H.one a e ∧ H.basic a i e) ∧
    ∀ h ∈ J, ∀ d : Row, Entry V K L Y h d → ∀ i, pairSet h i ∈ f ↔ d.atIndex i d.e
  hosts : ∀ h ∈ J, ∀ d : Row, Entry V K L Y h d →
    Reads H h d ∧ H.Basis C h d.e ∧ H.Operations h d.e

theorem normalizeHosts (c : Frame V m) (C : Coding V O K Rl) (ord : PresentedOrdinal K ι)
    (hj : J ∈ V) (r : Presentations V N K J L Y) :
    ∃ H : Hosts V, Normalized C J L Y H := by
  obtain ⟨W,l,w⟩ := r.listed c hj C.kappa
  obtain ⟨H,ds⟩ := normalize c l C.kappa
  refine ⟨H,ds,⟨W,l,w⟩,?_,?_⟩
  · obtain ⟨f,hf,q⟩ := identityFamily c hj C.kappa H
    refine ⟨_,hf,q,fun h hh d hd i => ?_⟩
    have p := readback c l ds hd
    rw [memberPair q]
    constructor
    · rintro ⟨_,_,x,_,ux,bx⟩
      have e := (p.one _).mp ux
      exact (p.basic _ _).mp ((PSet.Mem.congr_left
        (pairSet_congr (PSet.Equiv.refl (pairSet h i)) e)).mp bx)
    exact fun u => ⟨hh,(hd.laws.basicPoint u).1,_,p.pool _ hd.laws.unit,
      (p.one _).mpr (.refl _),(p.basic _ _).mpr u⟩
  intro h hh d hd
  obtain ⟨a,ha,u⟩ := r.rows _ hh
  have pa := readback c l ds ha
  have p := readback c l ds hd
  have e := (p.one _).mp ((pa.one _).mpr (.refl _))
  exact ⟨p,p.basis hd.laws (C := C)
    (moveAlternative C e (hostAlternative c C ord ha.laws u pa)),p.operations hd.laws⟩

end IU1795.Ordinary.Normalize
end
