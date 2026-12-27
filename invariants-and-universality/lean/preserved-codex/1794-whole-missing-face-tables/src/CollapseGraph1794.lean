import UniformBound1794

/-! A purported partial cover in the extension gives a total internal
function with the same target coverage by bounded separation. -/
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

def TotalEdge (K f a x y : Obj.{u}) :=
  pairSet x y ∈ f ∨ (y.Equiv a ∧ ¬∃ z ∈ K, pairSet x z ∈ f)

theorem Bound.complete_test (l : Bound V C R g e k T S) :
    Test V C g T k (fun v => ∃ x ∈ v 1, ∃ y ∈ v 2, (v 0).Equiv (pairSet x y) ∧
      TotalEdge (v 2) (v 3) (v 4) x y) :=
  l.someTest 1 5 (l.someTest 2 6 (l.andTest (l.pairTest 0 5 6)
    (l.orTest (l.edgeTest 3 5 6) (l.andTest (l.eqTest 6 4)
      (l.notTest (l.someTest 2 7 (l.edgeTest 3 5 7)))))))

theorem Context.total_cover (l : Context V C R g e k)
    (hk : K ∈ byNames V C g) (hj : J ∈ byNames V C g) (ha : a ∈ K)
    (le : SetAtMost (byNames V C g) K J) :
    ∃ f ∈ byNames V C g, SetFunction J K f ∧ ∀ y ∈ K, ∃ x ∈ J, pairSet x y ∈ f := by
  obtain ⟨f,hf,u,s⟩ := le
  obtain ⟨p,hp,prod⟩ := l.products hj hk
  obtain ⟨Z,hz,r⟩ := l.select hp hj hk hf (trans_extension l.d.trans hk ha) _
    (fun L => L.complete_test)
  have eq (x) (hx : x ∈ J) (y) (hy : y ∈ K) :
      pairSet x y ∈ Z ↔ TotalEdge K f a x y := by
    constructor
    · intro h
      obtain ⟨b,_,c,_,e',t⟩ := ((r _).mp h).2
      obtain ⟨ex,ey⟩ := groundPair_inj e'
      change TotalEdge K f a b c at t
      rcases t with t|⟨u,v⟩
      · exact .inl ((PSet.Mem.congr_left (pairSet_congr ex ey)).mpr t)
      exact .inr ⟨ey.trans u,fun ⟨_,hw,q⟩ => v ⟨_,hw,
        (PSet.Mem.congr_left (pairSet_congr ex (.refl _))).mp q⟩⟩
    · exact fun h => (r _).mpr ⟨(prod _).mpr ⟨_,hx,_,hy,.refl _⟩,_,hx,_,hy,.refl _,h⟩
  refine ⟨_,hz,⟨fun z h => (prod _).mp ((r _).mp h).1,fun x hx => ⟨?_,?_⟩⟩,?_⟩
  · by_cases h : ∃ y ∈ K, pairSet x y ∈ f
    · obtain ⟨_,hy,e'⟩ := h
      exact ⟨_,hy,(eq _ hx _ hy).mpr (.inl e')⟩
    exact ⟨_,ha,(eq _ hx _ ha).mpr (.inr ⟨.refl _,h⟩)⟩
  · intro y hy z hz' i j
    rcases (eq _ hx _ hy).mp i with m|m <;> rcases (eq _ hx _ hz').mp j with n|n
    · exact u _ hx _ hy _ hz' m n
    · exact (n.2 ⟨_,hy,m⟩).elim
    · exact (m.2 ⟨_,hz',n⟩).elim
    · exact m.1.trans n.1.symm
  · intro y hy
    obtain ⟨_,hx,i⟩ := s _ hy
    exact ⟨_,hx,(eq _ hx _ hy).mpr (.inl i)⟩

end IU1794.Extension.Internal.Ordinary.Total
end
