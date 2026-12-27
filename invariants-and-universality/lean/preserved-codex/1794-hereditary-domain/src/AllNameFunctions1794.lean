import FunctionPredicate1794

/-! The entire internal graph-function space between any two sets in
the same ordinary extension, from a ground hereditary name. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
variable {T S : Obj.{u}}

namespace Context
variable (l : Context V C R g e k)
include l

set_option maxHeartbeats 1200000 in
theorem function_name (ha : a ∈ V) (na : IsName C a) (hb : b ∈ V) (nb : IsName C b) :
    ∃ d ∈ V, IsName C d ∧
      FullFunctions (byNames V C g) (evalAt C g a) (evalAt C g b) (evalAt C g d) := by
  obtain ⟨d,hd,nd,cart⟩ := l.product_name ha na hb nb
  obtain ⟨w,hw,nw,pow⟩ := l.power_name hd nd
  obtain ⟨D,hD,sp⟩ := l.spread hw
  obtain ⟨T,S,L,ht,hwt⟩ := l.bound (l.d.pair ha hb) hw
  have hat := L.tr ht (PSet.mem_pair.mpr (Or.inl (PSet.Equiv.refl _)))
  have hbt := L.tr ht (PSet.mem_pair.mpr (Or.inr (PSet.Equiv.refl _)))
  obtain ⟨_,F,df,ef,rf⟩ := L.functionTest
  let v (x : Obj.{u}) := put (put (fun _ => x) 1 a) 2 b
  have valid (x) (hx : x ∈ T) (nx : IsName C x) : Valid T C (v x) := by
    intro i
    unfold v put
    split
    · exact ⟨hbt,nb⟩
    split
    · exact ⟨hat,na⟩
    exact ⟨hx,nx⟩
  let P' := fun x => SetFunction (evalAt C g a) (evalAt C g b) x
  have ok (x) (hx : x ∈ T) (nx : IsName C x) :
      P' (evalAt C g x) ↔ ∃ p, k p ∈ g ∧ F (v x) (k p) := rf _ (valid _ hx nx)
  have ext (x y : Obj.{u}) (e : x.Equiv y) (h : P' x) : P' y := by
    simpa only [P',SetFunction,PSet.Mem.congr_right e] using h
  have fm : Formula V (fun z : Obj.{u} => ∃ x ∈ T, ∃ p ∈ C, z.Equiv (pairSet x p) ∧
      ∃ q ∈ C, pairSet p q ∈ R ∧ F (v x) q) := by
    apply Formula.some (.param L.t)
    apply Formula.some (.param l.c)
    apply Formula.conj (.eq (.lift (.lift .root)) (.pair (.lift .here) .here))
    apply Formula.some (.param l.c)
    refine .conj (.mem (.pair (.lift .here) .here) (.param l.r)) ?_
    refine df _ (fun t : ((Obj.{u} × Obj.{u}) × Obj.{u}) × Obj.{u} => v t.1.1.2) ?_ _ .here
    intro i
    by_cases h₂ : i = 2
    · simp only [v,put,ite_eq_left h₂]
      exact .param hb
    by_cases h₁ : i = 1
    · simp only [v,put,ite_eq_right h₂,ite_eq_left h₁]
      exact .param ha
    simp only [v,put,ite_eq_right h₂,ite_eq_right h₁]
    exact .lift (.lift .here)
  obtain ⟨s,hs,sub,test⟩ := l.keep nw hD sp L.tr hwt P' (fun x => F (v x))
    fm (fun _ => ef _) ok ext
  refine ⟨s,hs,sub_name sp nw sub,fun f hf => (test _).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  exact (pow _ hf).mpr (PSet.subset_iff.mpr fun z hz => (cart z).mpr (h.1 _ hz))

theorem functions (ha : a ∈ byNames V C g) (hb : b ∈ byNames V C g) :
    ∃ p ∈ byNames V C g, FullFunctions (byNames V C g) a b p := by
  obtain ⟨x,hx,nx,ex⟩ := in_extension.mp ha
  obtain ⟨y,hy,ny,ey⟩ := in_extension.mp hb
  obtain ⟨p,hp,np,h⟩ := l.function_name hx nx hy ny
  refine ⟨_,in_extension.mpr ⟨_,hp,np,.refl _⟩,?_⟩
  simpa only [FullFunctions,SetFunction,PSet.Mem.congr_right ex,PSet.Mem.congr_right ey] using h

end Context
end IU1794.Extension.Internal.Ordinary.Total
end
