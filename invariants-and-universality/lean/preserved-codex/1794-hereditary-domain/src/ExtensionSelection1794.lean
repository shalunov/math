import MixedReflection1794

/-! Separation of subsets in the ordinary extension using actual bounded tests.
Four parameter slots suffice for the reading graph and for images. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

def slots (x a b c d : Obj.{u}) : Env.{u}
  | 0 => x
  | 1 => a
  | 2 => b
  | 3 => c
  | _ => d

theorem slots_congr {a' b' c c' d d' : Obj.{u}} (h : x.Equiv y) (u : a.Equiv a')
    (v : b.Equiv b') (s : c.Equiv c') (t : d.Equiv d') :
    ∀ i, (slots x a b c d i).Equiv (slots y a' b' c' d' i)
  | 0 => h
  | 1 => u
  | 2 => v
  | 3 => s
  | _+4 => t

namespace Context
variable (l : Context V C R g e k) {c d : Obj.{u}}
include l

set_option maxHeartbeats 1800000 in
theorem select (hz : z ∈ byNames V C g) (ha : a ∈ byNames V C g)
    (hb : b ∈ byNames V C g) (hc : c ∈ byNames V C g) (hd : d ∈ byNames V C g)
    (f : Env.{u} → Prop) (test : ∀ {T S}, Bound V C R g e k T S → Test V C g T k f) :
    ∃ w ∈ byNames V C g, ∀ x, x ∈ w ↔ x ∈ z ∧ f (slots x a b c d) := by
  obtain ⟨A,hA,nA,eA⟩ := in_extension.mp ha
  obtain ⟨B',hB,nB,eB⟩ := in_extension.mp hb
  obtain ⟨J,hJ,nJ,eJ⟩ := in_extension.mp hc
  obtain ⟨K,hK,nK,eK⟩ := in_extension.mp hd
  obtain ⟨Z,hZ,nZ,eZ⟩ := in_extension.mp hz
  obtain ⟨D,hD,sp⟩ := l.spread hZ
  obtain ⟨T,S,L,ht,hzt⟩ := l.bound (l.d.pair (l.d.pair hA hB) (l.d.pair hJ hK)) hZ
  have unpack {i j : Obj.{u}} (m : ({i,j} : Obj.{u}) ∈ T) : i ∈ T ∧ j ∈ T :=
    ⟨L.tr m (PSet.mem_pair.mpr (.inl (.refl _))),L.tr m (PSet.mem_pair.mpr (.inr (.refl _)))⟩
  obtain ⟨ta,tb⟩ := unpack (unpack ht).1
  obtain ⟨tj,tk⟩ := unpack (unpack ht).2
  obtain ⟨sf,F,df,ef,rf⟩ := test L
  let v (x : Obj.{u}) := slots x A B' J K
  have valid (x) (hx : x ∈ T) (nx : IsName C x) : Valid T C (v x)
    | 0 => ⟨hx,nx⟩
    | 1 => ⟨ta,nA⟩
    | 2 => ⟨tb,nB⟩
    | 3 => ⟨tj,nJ⟩
    | _+4 => ⟨tk,nK⟩
  have fm : Formula V (fun z : Obj.{u} => ∃ x ∈ T, ∃ p ∈ C, z.Equiv (pairSet x p) ∧
      ∃ q ∈ C, pairSet p q ∈ R ∧ F (v x) q) := by
    apply Formula.some (.param L.t)
    apply Formula.some (.param l.c)
    apply Formula.conj (.eq (.lift (.lift .root)) (.pair (.lift .here) .here))
    apply Formula.some (.param l.c)
    refine .conj (.mem (.pair (.lift .here) .here) (.param l.r)) ?_
    refine df _ (fun t : ((Obj.{u} × Obj.{u}) × Obj.{u}) × Obj.{u} => v t.1.1.2) ?_ _ .here
    rintro (_|_|_|_|i)
    · exact .lift (.lift .here)
    · exact .param hA
    · exact .param hB
    · exact .param hJ
    · exact .param hK
  have ok (x) (hx : x ∈ T) (nx : IsName C x) :
      f (slots (evalAt C g x) a b c d) ↔ ∃ p, k p ∈ g ∧ F (v x) (k p) := by
    refine (sf _ (values C g (v x)) ?_).trans (rf _ (valid _ hx nx))
    rintro (_|_|_|_|i)
    · exact .refl _
    · exact eA
    · exact eB
    · exact eJ
    · exact eK
  obtain ⟨w,hw,sub,tw⟩ := l.keep nZ hD sp L.tr hzt (fun x => f (slots x a b c d))
    (fun x => F (v x)) fm (fun _ => ef _) ok (fun _ _ h =>
      (sf _ _ (slots_congr h (.refl _) (.refl _) (.refl _) (.refl _))).mp)
  exact ⟨_,in_extension.mpr ⟨_,hw,sub_name sp nZ sub,.refl _⟩,
    fun x => (tw x).trans (and_congr_left' (PSet.Mem.congr_right eZ).symm)⟩
end Context

end IU1794.Extension.Internal.Ordinary.Total
end
