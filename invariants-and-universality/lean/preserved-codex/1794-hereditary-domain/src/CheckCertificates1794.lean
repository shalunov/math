import AllNameFunctions1794

/-! Bounded collection is used for the ground check-name construction.
A certificate is a set of ordered edges. It need not be functional.
Well-foundedness forces every edge to have its intended value. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {F H : Obj.{u}}

def Collection (V : Obj.{u}) :=
  ∀ ⦃a⦄, a ∈ V → ∀ f : Obj.{u} → Obj.{u} → Prop,
    Formula V (fun t : Obj.{u} × Obj.{u} => f t.1 t.2) →
    (∀ x ∈ a, ∃ y ∈ V, f x y) →
    ∃ s ∈ V, (∀ x ∈ a, ∃ y ∈ s, f x y) ∧ ∀ y ∈ s, ∃ x ∈ a, f x y

def Node (C F a y : Obj.{u}) :=
  (∀ w ∈ y, ∃ t ∈ w, ∃ z ∈ t, ∃ p ∈ C, w.Equiv (pairSet z p) ∧
    ∃ x ∈ a, pairSet x z ∈ F) ∧
  ∀ x ∈ a, ∀ p ∈ C, ∃ w ∈ y, ∃ t ∈ w, ∃ z ∈ t,
    w.Equiv (pairSet z p) ∧ pairSet x z ∈ F

def Certificate (C F : Obj.{u}) :=
  ∀ w ∈ F, ∃ t ∈ w, ∃ x ∈ t, ∃ y ∈ t, w.Equiv (pairSet x y) ∧ Node C F x y

def Reaches (F x : Obj.{u}) :=
  ∃ w ∈ F, ∃ t ∈ w, ∃ y ∈ t, w.Equiv (pairSet x y)

theorem both (x y : Obj.{u}) : ∃ t ∈ pairSet x y, x ∈ t ∧ y ∈ t :=
  ⟨{x,y},PSet.mem_pair.mpr (.inr (.refl _)),PSet.mem_pair.mpr (.inl (.refl _)),
    PSet.mem_pair.mpr (.inr (.refl _))⟩

theorem reaches (h : pairSet x y ∈ F) : Reaches F x := by
  obtain ⟨_,ht,_,hy⟩ := both x y
  exact ⟨_,h,_,ht,_,hy,.refl _⟩

theorem Node.extend (h : Node C F x y) (sub : F ⊆ H) : Node C H x y := by
  constructor
  · intro w hw
    obtain ⟨t,ht,z,hz,p,hp,e,a,ha,he⟩ := h.1 _ hw
    exact ⟨t,ht,z,hz,p,hp,e,a,ha,PSet.subset_iff.mp sub he⟩
  · intro a ha p hp
    obtain ⟨w,hw,t,ht,z,hz,e,he⟩ := h.2 _ ha _ hp
    exact ⟨w,hw,t,ht,z,hz,e,PSet.subset_iff.mp sub he⟩

theorem Certificate.node (h : Certificate C F) (e : pairSet x y ∈ F) : Node C F x y := by
  obtain ⟨_,_,a,_,b,_,he,hn⟩ := h _ e
  obtain ⟨ex,ey⟩ := groundPair_inj he
  simpa only [Node,PSet.Mem.congr_right ex,PSet.Mem.congr_right ey] using hn

theorem Certificate.join (d : Ground V) (ha : a ∈ V) (h : ∀ y ∈ a, Certificate C y) :
    ∃ F ∈ V, Certificate C F ∧ ∀ y ∈ a, y ⊆ F := by
  obtain ⟨F,hf,df⟩ := d.union ha
  have sub (y) (hy : y ∈ a) : y ⊆ F := PSet.subset_iff.mpr fun _ hz => (df _).mpr ⟨_,hy,hz⟩
  refine ⟨F,hf,?_,sub⟩
  intro w hw
  obtain ⟨y,hy,hw'⟩ := (df _).mp hw
  obtain ⟨_,ht,_,hx,_,hz,e,hn⟩ := h y hy w hw'
  exact ⟨_,ht,_,hx,_,hz,e,hn.extend (sub _ hy)⟩

theorem Certificate.add (d : Ground V) (hf : F ∈ V) (h : Certificate C F)
    (hx : x ∈ V) (hy : y ∈ V) (hn : Node C F x y) :
    ∃ H ∈ V, Certificate C H ∧ Reaches H x := by
  obtain ⟨H,hh,dh⟩ := d.adjoin hf (d.ordered hx hy)
  have sub : F ⊆ H := PSet.subset_iff.mpr fun _ hz => (dh _).mpr (.inl hz)
  refine ⟨H,hh,?_,reaches ((dh _).mpr (.inr (.refl _)))⟩
  intro w hw
  rcases (dh _).mp hw with e|e
  · obtain ⟨_,ht,_,hr,_,hs,eq,h'⟩ := h _ e
    exact ⟨_,ht,_,hr,_,hs,eq,h'.extend sub⟩
  · obtain ⟨t,ht,h₁,h₂⟩ := both x y
    exact ⟨t,(PSet.Mem.congr_right e).mpr ht,x,h₁,y,h₂,e,hn.extend sub⟩

theorem Certificate.interprets (h : Certificate C F) (hg : SetGeneric V C R g)
    (he : pairSet a y ∈ F) : IsName C y ∧ (evalAt C g y).Equiv a := by
  induction a using PSet.mem_wf.induction generalizing y with
  | h a ih =>
    have hn := h.node he
    constructor
    · apply intro_name
      intro w hw
      obtain ⟨_,_,z,_,p,hp,e,x,hx,ex⟩ := hn.1 _ hw
      exact ⟨_,(ih _ hx ex).1,_,hp,e⟩
    apply PSet.Mem.ext
    intro x
    rw [eval_edge]
    constructor
    · rintro ⟨z,p,_,_,hw,ex⟩
      obtain ⟨_,_,_,_,_,_,e,t,ht,et⟩ := hn.1 _ hw
      have ez := (groundPair_inj e).1
      exact (PSet.Mem.congr_left
        ((ex.trans (eval_congr _ _ ez)).trans (ih _ ht et).2)).mpr ht
    · intro hx
      obtain ⟨p,hp⟩ := hg.2.1
      have hc := PSet.subset_iff.mp hg.1 hp
      obtain ⟨w,hw,_,_,z,_,e,hz⟩ := hn.2 _ hx _ hc
      exact ⟨_,p,hc,hp,(PSet.Mem.congr_left e).mp hw,(ih _ hx hz).2.symm⟩
end IU1794.Extension.Internal.Ordinary.Total
end
