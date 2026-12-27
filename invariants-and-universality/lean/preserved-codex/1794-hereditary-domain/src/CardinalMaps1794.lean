import PowerReading1794

/-! Internal composition of partial covers and a ground comparison
of powers by inverse image. No ambient function is added to either universe. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

variable {T S f h d : Obj.{u}}

def Composite (b f h z : Obj.{u}) :=
  ∃ u ∈ z, ∃ x ∈ u, ∃ y ∈ u, z.Equiv (pairSet x y) ∧
    ∃ t ∈ b, pairSet x t ∈ f ∧ pairSet t y ∈ h

theorem composite_pair :
    Composite b f h (pairSet x y) ↔ ∃ t ∈ b, pairSet x t ∈ f ∧ pairSet t y ∈ h := by
  constructor
  · rintro ⟨_,_,_,_,_,_,e',_,ht,hx,hy⟩
    obtain ⟨ex,ey⟩ := groundPair_inj e'
    exact ⟨_,ht,(PSet.Mem.congr_left (pairSet_congr ex (.refl _))).mpr hx,
      (PSet.Mem.congr_left (pairSet_congr (.refl _) ey)).mpr hy⟩
  · intro hx
    obtain ⟨_,ht,h₁,h₂⟩ := both x y
    exact ⟨_,ht,_,h₁,_,h₂,.refl _,hx⟩

theorem Bound.compTest (L : Bound V C R g e k T S) :
    Test V C g T k (fun v => Composite (v 1) (v 2) (v 3) (v 0)) :=
  L.someTest 0 4 (L.someTest 4 5 (L.someTest 4 6 (L.andTest (L.pairTest 0 5 6)
    (L.someTest 1 7 (L.andTest (L.edgeTest 2 5 7) (L.edgeTest 3 7 6))))))

theorem Context.compose (l : Context V C R g e k) (ha : a ∈ byNames V C g)
    (hb : b ∈ byNames V C g) (hd : d ∈ byNames V C g)
    (ab : SetAtMost (byNames V C g) a b) (bd : SetAtMost (byNames V C g) b d) :
    SetAtMost (byNames V C g) a d := by
  obtain ⟨h,hh,uh,sh⟩ := ab
  obtain ⟨f,hf,uf,sf⟩ := bd
  obtain ⟨p,hp,cart⟩ := l.products hd ha
  obtain ⟨w,hw,m⟩ := l.select hp hb hf hh ha _ (fun L => L.compTest)
  refine ⟨_,hw,?_,?_⟩
  · intro x hx y hy z hz e₁ e₂
    obtain ⟨t,ht,u,v⟩ := composite_pair.mp ((m _).mp e₁).2
    obtain ⟨s,hs,u',v'⟩ := composite_pair.mp ((m _).mp e₂).2
    exact uh _ ht _ hy _ hz v ((PSet.Mem.congr_left
      (pairSet_congr (uf _ hx _ ht _ hs u u') (.refl _))).mpr v')
  · intro y hy
    obtain ⟨t,ht,u⟩ := sh _ hy
    obtain ⟨x,hx,v⟩ := sf _ ht
    exact ⟨_,hx,(m _).mpr ⟨(cart _).mpr ⟨_,hx,_,hy,.refl _⟩,composite_pair.mpr ⟨_,ht,v,u⟩⟩⟩

def Pull (a b f x y : Obj.{u}) :=
  ∀ z ∈ a, z ∈ x ↔ ∃ w ∈ b, pairSet z w ∈ f ∧ w ∈ y

set_option maxHeartbeats 1500000 in
theorem Ground.power_le (l : Ground V) (ha : a ∈ V) (hb : b ∈ V) (hs : S ∈ V)
    (ht : T ∈ V) (ps : FullSubsets V a S) (pt : FullSubsets V b T)
    (le : SetAtMost V b a) : SetAtMost V T S := by
  obtain ⟨f,hf,u,v⟩ := le
  obtain ⟨p,hp,m⟩ := l.product hs ht
  have fm : Formula V (fun z : Obj.{u} => ∃ x ∈ S, ∃ y ∈ T, z.Equiv (pairSet x y) ∧
      Pull a b f x y) := by
    unfold Pull
    simp only [iff_iff_implies_and_implies]
    ground_formula
  obtain ⟨w,hw,dw⟩ := l.sep hp _ fm
  have step (x y) (h : pairSet x y ∈ w) : Pull a b f x y := by
    obtain ⟨_,_,_,_,e',t⟩ := ((dw _).mp h).2
    obtain ⟨ex,ey⟩ := groundPair_inj e'
    simpa only [Pull,PSet.Mem.congr_right ex,PSet.Mem.congr_right ey] using t
  have sub (y) (hy : y ∈ T) := PSet.subset_iff.mp ((pt _ (l.trans ht hy)).mp hy)
  have inc (x y z) (hy : y ∈ T) (e₁ : pairSet x y ∈ w) (e₂ : pairSet x z ∈ w)
      (t) (ty : t ∈ y) : t ∈ z := by
    obtain ⟨s,sa,hst⟩ := v _ (sub _ hy ty)
    have sx := (step _ _ e₁ _ sa).mpr ⟨_,sub _ hy ty,hst,ty⟩
    obtain ⟨_,tb,hs',tz⟩ := (step _ _ e₂ _ sa).mp sx
    exact (PSet.Mem.congr_left (u _ sa _ (sub _ hy ty) _ tb hst hs')).mpr tz
  refine ⟨_,hw,fun x _ y hy z hz e₁ e₂ => PSet.Mem.ext fun t =>
    ⟨inc x y z hy e₁ e₂ t,inc x z y hz e₂ e₁ t⟩,?_⟩
  intro y hy
  have yv := l.trans ht hy
  have fm' : Formula V (fun z : Obj.{u} => ∃ t ∈ b, pairSet z t ∈ f ∧ t ∈ y) := by ground_formula
  obtain ⟨x,hx,dx⟩ := l.sep ha _ fm'
  have xs := (ps _ hx).mpr (PSet.subset_iff.mpr fun z h => ((dx _).mp h).1)
  exact ⟨_,xs,(dw _).mpr ⟨(m _).mpr ⟨_,xs,_,hy,.refl _⟩,_,xs,_,hy,.refl _,
    fun z hz => (dx z).trans (and_iff_right hz)⟩⟩

end IU1794.Extension.Internal.Ordinary.Total
end
