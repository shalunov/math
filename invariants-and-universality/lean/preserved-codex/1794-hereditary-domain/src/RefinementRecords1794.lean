import PowerBijection1794

/-! Ground certificates for the hereditary expansion to all stronger
conditions. A certificate can be united with any others before adding a node. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

variable {F H : Obj.{u}}

def Expanded (C R F a y : Obj.{u}) :=
  (∀ w ∈ y, ∃ t ∈ w, ∃ z ∈ t, ∃ p ∈ C, w.Equiv (pairSet z p) ∧
    ∃ u ∈ a, ∃ v ∈ u, ∃ x ∈ v, ∃ q ∈ C, u.Equiv (pairSet x q) ∧ pairSet p q ∈ R ∧
      pairSet x z ∈ F) ∧
  ∀ u ∈ a, ∀ v ∈ u, ∀ x ∈ v, ∀ q ∈ C, u.Equiv (pairSet x q) →
    ∀ p ∈ C, pairSet p q ∈ R → ∃ w ∈ y, ∃ t ∈ w, ∃ z ∈ t,
      w.Equiv (pairSet z p) ∧ pairSet x z ∈ F

def Record (C R F : Obj.{u}) :=
  ∀ w ∈ F, ∃ t ∈ w, ∃ x ∈ t, ∃ y ∈ t, w.Equiv (pairSet x y) ∧ Expanded C R F x y

def Recorded (C F w : Obj.{u}) :=
  ∃ v ∈ w, ∃ x ∈ v, ∃ q ∈ C, w.Equiv (pairSet x q) ∧ Reaches F x

theorem Expanded.extend (h : Expanded C R F x y) (sub : F ⊆ H) : Expanded C R H x y := by
  constructor
  · intro w hw
    obtain ⟨_,ht,_,hz,_,hp,e,_,hu,_,hv,_,hx,_,hq,eq,le,he⟩ := h.1 _ hw
    exact ⟨_,ht,_,hz,_,hp,e,_,hu,_,hv,_,hx,_,hq,eq,le,PSet.subset_iff.mp sub he⟩
  · intro u hu v hv a ha q hq eq p hp le
    obtain ⟨_,hw,_,ht,_,hz,e,he⟩ := h.2 _ hu _ hv _ ha _ hq eq _ hp le
    exact ⟨_,hw,_,ht,_,hz,e,PSet.subset_iff.mp sub he⟩

theorem Record.node (h : Record C R F) (e : pairSet x y ∈ F) : Expanded C R F x y := by
  obtain ⟨_,_,a,_,b,_,he,hn⟩ := h _ e
  obtain ⟨ex,ey⟩ := groundPair_inj he
  simpa only [Expanded,PSet.Mem.congr_right ex,PSet.Mem.congr_right ey] using hn

theorem Record.join (d : Ground V) (ha : a ∈ V) (h : ∀ y ∈ a, Record C R y) :
    ∃ F ∈ V, Record C R F ∧ ∀ y ∈ a, y ⊆ F := by
  obtain ⟨F,hf,df⟩ := d.union ha
  have sub (y) (hy : y ∈ a) : y ⊆ F := PSet.subset_iff.mpr fun _ hz => (df _).mpr ⟨_,hy,hz⟩
  refine ⟨F,hf,?_,sub⟩
  intro w hw
  obtain ⟨y,hy,hw'⟩ := (df _).mp hw
  obtain ⟨_,ht,_,hx,_,hz,e,hn⟩ := h y hy w hw'
  exact ⟨_,ht,_,hx,_,hz,e,hn.extend (sub _ hy)⟩

theorem Record.add (d : Ground V) (hf : F ∈ V) (h : Record C R F)
    (hx : x ∈ V) (hy : y ∈ V) (hn : Expanded C R F x y) :
    ∃ H ∈ V, Record C R H ∧ Reaches H x := by
  obtain ⟨H,hh,dh⟩ := d.adjoin hf (d.ordered hx hy)
  have sub : F ⊆ H := PSet.subset_iff.mpr fun _ hz => (dh _).mpr (.inl hz)
  refine ⟨H,hh,?_,reaches ((dh _).mpr (.inr (.refl _)))⟩
  intro w hw
  rcases (dh _).mp hw with e|e
  · obtain ⟨_,ht,_,hr,_,hs,eq,h'⟩ := h _ e
    exact ⟨_,ht,_,hr,_,hs,eq,h'.extend sub⟩
  · obtain ⟨t,ht,h₁,h₂⟩ := both x y
    exact ⟨t,(PSet.Mem.congr_right e).mpr ht,x,h₁,y,h₂,e,hn.extend sub⟩

end IU1794.Extension.Internal.Ordinary.Total
end
