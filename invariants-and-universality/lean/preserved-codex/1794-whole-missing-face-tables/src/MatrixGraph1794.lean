import MatrixTest1794

/-! The entire family of rows of a three-place relation is a graph in the extension. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
variable {O : Obj.{u}}

theorem Producer.read_matrix (p : Producer V C R g e k)
    (hz : Z ∈ V) (ho : O ∈ V) (hh : H ∈ V)
    (hs : S ∈ byNames V C g) (sub : FullSubsets (byNames V C g) O S) :
    ∃ F ∈ byNames V C g, SetFunction Z S F ∧
      ∀ w ∈ Z, ∀ y ∈ S, pairSet w y ∈ F ↔ MatrixRow O H g w y := by
  have l := p.context
  have old := PSet.subset_iff.mp p.old
  obtain ⟨_,ht,cart⟩ := l.products (old hz) hs
  obtain ⟨F,hf,r⟩ := l.select ht (old ho) (old hh) p.generic hs _ (fun L => L.readsTest)
  have eq (w) (hw : w ∈ Z) (y) (hy : y ∈ S) :
      pairSet w y ∈ F ↔ MatrixRow O H g w y := by
    rw [r]
    constructor
    · rintro ⟨_,_,_,x,_,z,_,eq,m⟩
      obtain ⟨ew,ey⟩ := groundPair_inj eq
      change MatrixRow O H g x z at m
      simpa only [MatrixRow,tag3,PSet.Mem.congr_right ey,
        PSet.Mem.congr_left (pairSet_congr (pairSet_congr ew (.refl _)) (.refl _))] using m
    · obtain ⟨_,hu,h₁,h₂⟩ := both w y
      exact fun m => ⟨(cart _).mpr ⟨_,hw,_,hy,.refl _⟩,_,hu,_,h₁,_,h₂,.refl _,m⟩
  have inc (y) (hy : y ∈ S) := PSet.subset_iff.mp ((sub y (p.transitive hs hy)).mp hy)
  refine ⟨_,hf,⟨fun z h => (cart z).mp ((r _).mp h).1,fun w hw => ⟨?_,?_⟩⟩,eq⟩
  · obtain ⟨y,hy,dy⟩ := l.select (old ho) (old (l.d.trans hz hw)) (old hh) p.generic hs _
      (fun L => L.someTest 3 4 (L.tripleTest 2 1 0 4))
    have h := (sub _ hy).mpr (PSet.subset_iff.mpr fun _ h => ((dy _).mp h).1)
    exact ⟨_,h,(eq _ hw _ h).mpr fun x hx => (dy x).trans (and_iff_right hx)⟩
  · intro y hy z hz' a b
    have u := (eq _ hw _ hy).mp a
    have v := (eq _ hw _ hz').mp b
    exact PSet.Mem.ext fun x => ⟨fun h => (v x (inc _ hy h)).mpr ((u x (inc _ hy h)).mp h),
      fun h => (u x (inc _ hz' h)).mpr ((v x (inc _ hz' h)).mp h)⟩

def Characteristic (Y a b x y : Obj.{u}) := (x ∈ Y ∧ y.Equiv a) ∨ (x ∉ Y ∧ y.Equiv b)

theorem Bound.charTest (L : Bound V C R g e k T S) :
    Test V C g T k (fun v => ∃ u ∈ v 0, ∃ x ∈ u, ∃ y ∈ u, (v 0).Equiv (pairSet x y) ∧
      Characteristic (v 1) (v 2) (v 3) x y) :=
  L.someTest 0 4 (L.someTest 4 5 (L.someTest 4 6 (L.andTest (L.pairTest 0 5 6)
    (L.orTest (L.andTest (L.memTest 5 1) (L.eqTest 6 2))
      (L.andTest (L.notTest (L.memTest 5 1)) (L.eqTest 6 3))))))

theorem Context.characteristic (l : Context V C R g e k)
    (ho : O ∈ byNames V C g) (hk : K ∈ byNames V C g)
    (hy : Y ∈ byNames V C g) (ha : a ∈ K) (hb : b ∈ K) (ne : ¬a.Equiv b) :
    ∃ F ∈ byNames V C g, SetFunction O K F ∧ ∀ x ∈ O, pairSet x a ∈ F ↔ x ∈ Y := by
  obtain ⟨_,ht,cart⟩ := l.products ho hk
  have tr := trans_extension (C := C) (g := g) l.d.trans
  obtain ⟨F,hf,r⟩ := l.select ht hy (tr hk ha) (tr hk hb) hk _ (fun L => L.charTest)
  have eq (x) (hx : x ∈ O) (y) (h : y ∈ K) :
      pairSet x y ∈ F ↔ Characteristic Y a b x y := by
    rw [r]
    constructor
    · rintro ⟨_,_,_,u,_,v,_,e',m⟩
      obtain ⟨ex,ey⟩ := groundPair_inj e'
      change Characteristic Y a b u v at m
      rcases m with ⟨s,t⟩|⟨s,t⟩
      · exact .inl ⟨(PSet.Mem.congr_left ex).mpr s,ey.trans t⟩
      · exact .inr ⟨fun h => s ((PSet.Mem.congr_left ex).mp h),ey.trans t⟩
    · obtain ⟨_,hu,h₁,h₂⟩ := both x y
      exact fun m => ⟨(cart _).mpr ⟨_,hx,_,h,.refl _⟩,_,hu,_,h₁,_,h₂,.refl _,m⟩
  refine ⟨_,hf,⟨fun z h => (cart z).mp ((r _).mp h).1,fun x hx => ⟨?_,?_⟩⟩,?_⟩
  · by_cases h : x ∈ Y
    · exact ⟨_,ha,(eq _ hx _ ha).mpr (.inl ⟨h,.refl _⟩)⟩
    · exact ⟨_,hb,(eq _ hx _ hb).mpr (.inr ⟨h,.refl _⟩)⟩
  · intro y h z t i j
    rcases (eq _ hx _ h).mp i with s|s <;> rcases (eq _ hx _ t).mp j with r|r
    · exact s.2.trans r.2.symm
    · exact (r.1 s.1).elim
    · exact (s.1 r.1).elim
    · exact s.2.trans r.2.symm
  · intro x hx
    rw [eq _ hx _ ha]
    exact ⟨fun h => (h.resolve_right fun t => ne t.2).1,fun h => .inl ⟨h,.refl _⟩⟩

end IU1794.Extension.Internal.Ordinary.Total
end
