import BoundInitial1794

/-! Equivalence for every internal length, not only the minimizing ordinal. These are the actual range and membership tests for decoder families. -/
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
open IU1632
variable {I : Type (u+1)} {X : I → Type (u+1)} {s₀ : Spaces.{u}}
variable {l₀ : Coordinates X}
variable {U : Obj.{u}}

theorem Coordinates.Exact.lengths (p : Producer V C R g e k)
    (h : l₀.Exact V (byNames V C g) K Q s₀) (hj : J ∈ byNames V C g) :
    l₀.Arrays s₀ K (byNames V C g) J ↔ l₀.Families s₀ K (byNames V C g) J := by
  have dom := h.domain
  constructor
  · rintro ⟨W,hw,fn,r⟩
    obtain ⟨S,hs,u,fn',sur⟩ := p.context.range hj dom.rules hw fn
    refine ⟨_,(dom.families _ hs).mpr u,_,hw,fn',sur,fun A ha => ?_⟩
    obtain ⟨_,_,D,_,e',f⟩ := r _ ha
    obtain ⟨_,_,_,hd,e⟩ := fn'.1 _ e'
    exact ⟨D,(PSet.Mem.congr_left (groundPair_inj e).2).mpr hd,f⟩
  · rintro ⟨S,hs,W,hw,fn,sur,r⟩
    have u := (dom.families _ (p.transitive dom.catalogue hs)).mp hs
    refine ⟨_,hw,widen u fn,fun A ha => ?_⟩
    obtain ⟨D,hd,f⟩ := r _ ha
    obtain ⟨_,hi,e'⟩ := sur D hd
    exact ⟨_,hi,_,PSet.subset_iff.mp u hd,e',f⟩

def Coordinates.Complete (c : Coordinates X) (V U K Q S : Obj.{u}) (s : Spaces.{u}) :=
  c.Exact V U K Q s ∧ s.reals.Equiv S ∧ SetBijection U K s.reals ∧
    ∀ J ∈ U, (c.Arrays s K U J ↔ c.Families s K U J) ∧
      ((¬c.Families s K U J) ↔ ∀ W ∈ U, SetFunction J s.rules W →
        ∃ A ∈ s.outputs, ¬c.Row s K J W A)

theorem Coordinates.Exact.complete (p : Producer V C R g e k)
    (h : l₀.Exact V (byNames V C g) K Q s₀) (hs : S ∈ byNames V C g)
    (r : FullSubsets (byNames V C g) omegaCode S) (bij : SetBijection (byNames V C g) K S) :
    l₀.Complete V (byNames V C g) K Q S s₀ := by
  have dom := h.domain
  have tr := p.transitive
  have cont : RealSize (byNames V C g) omegaCode K := ⟨_,hs,r,bij⟩
  refine ⟨h,PSet.Mem.ext ?_,cont.identify tr dom.reals dom.subsets,
    fun J hj => ⟨h.lengths p hj,?_⟩⟩
  · exact fun _ => ⟨fun t => (r _ (tr dom.reals t)).mpr ((dom.subsets _ (tr dom.reals t)).mp t),
      fun t => (dom.subsets _ (tr hs t)).mpr ((r _ (tr hs t)).mp t)⟩
  · rw [← h.lengths p hj,Coordinates.Arrays]
    simp only [not_exists,not_and,not_forall]
    simp only [exists_prop]

end IU1794.Extension.Internal.Ordinary.Total
end
