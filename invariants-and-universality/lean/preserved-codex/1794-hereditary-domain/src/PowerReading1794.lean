import GroundSupports1794

/-! The map sending an old condition support to its reading by g is a set
in the extension and maps onto the entire internal power set. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

variable {T S D H : Obj.{u}}

def Reads (a g t y : Obj.{u}) :=
  ∀ x ∈ a, x ∈ y ↔ ∃ p ∈ g, pairSet x p ∈ t

theorem Bound.readTest (L : Bound V C R g e k T S) :
    Test V C g T k (fun v => ∃ t ∈ v 1, ∃ y ∈ v 2,
      (v 0).Equiv (pairSet t y) ∧ Reads (v 3) (v 4) t y) := by
  have r := L.someTest 4 8 (L.edgeTest 5 7 8)
  have m := L.memTest 7 6
  apply (L.someTest 1 5 (L.someTest 2 6 (L.andTest (L.pairTest 0 5 6)
    (L.allTest 3 7 (L.andTest (L.impTest m r) (L.impTest r m)))))).congr
  intro v
  simp only [Reads,iff_iff_implies_and_implies]
  exact ⟨id,id⟩

namespace Context
variable (l : Context V C R g e k)
include l

theorem reading (c : Collection V) (ha : a ∈ V) (hd : D ∈ V) (cart : Cartesian a C D)
    (hh : H ∈ V) (bank : FullSubsets V D H)
    (hs : S ∈ byNames V C g) (power : FullSubsets (byNames V C g) a S) :
    ∃ f ∈ byNames V C g, SetFunction H S f ∧ (∀ y ∈ S, ∃ t ∈ H, pairSet t y ∈ f) ∧
      ∀ t ∈ H, ∀ y ∈ S, pairSet t y ∈ f ↔ Reads a g t y := by
  have old := PSet.subset_iff.mp (old_included l.d c l.c l.gen)
  have tr := trans_extension (C := C) (g := g) l.d.trans
  have hg := l.generic_mem c
  obtain ⟨Z,hz,p⟩ := l.products (old hh) hs
  obtain ⟨f,hf,df⟩ := l.select hz (old hh) hs (old ha) hg _ (fun l => l.readTest)
  have eq (t) (ht : t ∈ H) (y) (hy : y ∈ S) :
      pairSet t y ∈ f ↔ Reads a g t y := by
    rw [df]
    constructor
    · rintro ⟨_,t',_,y',_,e',rd⟩
      obtain ⟨et,ey⟩ := groundPair_inj e'
      change Reads a g t' y' at rd
      simpa only [Reads,PSet.Mem.congr_right et,PSet.Mem.congr_right ey] using rd
    · exact fun r => ⟨(p _).mpr ⟨_,ht,_,hy,.refl _⟩,_,ht,_,hy,.refl _,r⟩
  have sub (y) (hy : y ∈ S) := PSet.subset_iff.mp ((power y (tr hs hy)).mp hy)
  refine ⟨_,hf,⟨fun z h => (p z).mp ((df _).mp h).1,fun t ht => ⟨?_,?_⟩⟩,?_,eq⟩
  · obtain ⟨y,hy,dy⟩ := l.select (old ha) hg (tr (old hh) ht) hg hg _
      (fun L => L.someTest 1 3 (L.edgeTest 2 0 3))
    have hy' := (power _ hy).mpr (PSet.subset_iff.mpr fun x h => ((dy x).mp h).1)
    exact ⟨_,hy',(eq _ ht _ hy').mpr fun x hx => (dy x).trans (and_iff_right hx)⟩
  · intro y hy z hz' he he'
    have ry := (eq _ ht _ hy).mp he
    have rz := (eq _ ht _ hz').mp he'
    exact PSet.Mem.ext fun x => ⟨fun h => (rz x (sub _ hy h)).mpr ((ry x (sub _ hy h)).mp h),
      fun h => (ry x (sub _ hz' h)).mpr ((rz x (sub _ hz' h)).mp h)⟩
  · intro y hy
    obtain ⟨t,ht,hsub,r⟩ := l.capture c ha hd cart (tr hs hy)
    have th := (bank t ht).mpr hsub
    exact ⟨_,th,(eq _ th _ hy).mpr r⟩

theorem power_bound (c : Collection V) (ha : a ∈ V)
    (hs : S ∈ byNames V C g) (power : FullSubsets (byNames V C g) a S) :
    ∃ D ∈ V, Cartesian a C D ∧ ∃ H ∈ V, FullSubsets V D H ∧ SetAtMost (byNames V C g) S H := by
  obtain ⟨d,hd,cx⟩ := l.d.product ha l.c
  obtain ⟨h,hh,p⟩ := l.d.power hd
  obtain ⟨f,hf,r,h',_⟩ := l.reading c ha hd cx hh p hs power
  exact ⟨_,hd,cx,_,hh,p,_,hf,fun _ ht => (r.2 _ ht).2,h'⟩

end Context

end IU1794.Extension.Internal.Ordinary.Total
end
