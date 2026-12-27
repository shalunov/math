import FirstCodes1794

/-! Take the union, internally, of the admissible subsets of Q. The
one-element enlargement establishing maximality also lies in the extension. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

variable {Q S i j A : Obj.{u}}
namespace Context
variable (l : Context V C R g e k)
include l

theorem maximal (hq : Q ∈ byNames V C g) (hs : S ∈ byNames V C g)
    (hi : i ∈ byNames V C g) (hj : j ∈ byNames V C g) :
    ∃ A ∈ byNames V C g, Closed Q S i j A ∧
      ∀ x ∈ Q, ∀ y ∈ S, First j x y → (∀ z ∈ Q, pairSet z y ∈ i → z ∈ A) → x ∈ A := by
  obtain ⟨P',hp,p⟩ := l.powers hq
  obtain ⟨D,hd,f⟩ := l.select hp hq hs hi hj _ (fun L => closed_test L)
  obtain ⟨A,ha,r⟩ := l.select hq hd hq hq hq _ (fun L => L.someTest 1 2 (L.memTest 0 2))
  have cl : Closed Q S i j A := by
    intro x hx
    obtain ⟨_,Z,hz,hxz⟩ := (r x).mp hx
    have m : Closed Q S i j Z := ((f _).mp hz).2
    obtain ⟨y,hy,h',t⟩ := m _ hxz
    exact ⟨_,hy,h',fun z hq' he => (r z).mpr ⟨hq',_,hz,t _ hq' he⟩⟩
  refine ⟨_,ha,cl,?_⟩
  intro x hx y hy h' t
  obtain ⟨Z,hz,dZ⟩ := l.select hq ha (trans_extension l.d.trans hq hx) ha ha _
    (fun L => L.orTest (L.memTest 0 1) (L.eqTest 0 2))
  have add (z) (h : z ∈ Q) (a : z ∈ A) : z ∈ Z := (dZ z).mpr ⟨h,.inl a⟩
  have cl' : Closed Q S i j Z := by
    intro z h
    rcases ((dZ z).mp h).2 with he|he
    · obtain ⟨_,hu,e',m⟩ := cl _ he
      exact ⟨_,hu,e',fun _ hq' v => add _ hq' (m _ hq' v)⟩
    · have ex : z.Equiv x := he
      have step : First j z y := by
        simpa only [First,PSet.Mem.congr_right ex,
          PSet.Mem.congr_left (pairSet_congr ex (.refl y))] using h'
      exact ⟨_,hy,step,fun _ hq' v => add _ hq' (t _ hq' v)⟩
  have sub : Z ⊆ Q := PSet.subset_iff.mpr fun _ h => ((dZ _).mp h).1
  exact (r _).mpr ⟨hx,_,(f Z).mpr ⟨(p _ hz).mpr sub,cl'⟩,
    (dZ x).mpr ⟨hx,.inr (.refl _)⟩⟩

theorem switching (hq : Q ∈ byNames V C g) (hs : S ∈ byNames V C g)
    (hi : i ∈ byNames V C g) (hj : j ∈ byNames V C g) (ha : A ∈ byNames V C g) :
    ∃ w ∈ byNames V C g, (∀ z ∈ w, ∃ x ∈ Q, ∃ y ∈ S, z.Equiv (pairSet x y)) ∧
      ∀ x ∈ Q, ∀ y ∈ S, pairSet x y ∈ w ↔ Switch i j A x y := by
  obtain ⟨p,hp,m⟩ := l.products hq hs
  obtain ⟨w,hw,dw⟩ := l.select hp ha hs hi hj _ (fun L => switch_test L)
  refine ⟨_,hw,fun z h => (m z).mp ((dw _).mp h).1,?_⟩
  intro x hx y hy
  constructor
  · intro he
    obtain ⟨_,_,u,_,v,_,e',r⟩ := ((dw _).mp he).2
    obtain ⟨ex,ey⟩ := groundPair_inj e'
    change Switch i j A u v at r
    simpa only [Switch,First,PSet.Mem.congr_right ex,PSet.Mem.congr_left ex,
      PSet.Mem.congr_left (pairSet_congr ex ey),
      PSet.Mem.congr_left (pairSet_congr (.refl _) ey)] using r
  · intro h
    obtain ⟨_,ht,h₁,h₂⟩ := both x y
    exact (dw _).mpr ⟨(m _).mpr ⟨_,hx,_,hy,.refl _⟩,_,ht,_,h₁,_,h₂,.refl _,h⟩
end Context

end IU1794.Extension.Internal.Ordinary.Total
end
