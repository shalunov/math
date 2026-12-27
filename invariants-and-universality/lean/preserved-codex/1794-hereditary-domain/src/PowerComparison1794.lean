import CardinalMaps1794

/-! Cardinal bounds on the actual power set of any old set in the
extension. The comparison parameter is the old power ordinal itself. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

variable {Q O S D : Obj.{u}}

theorem Context.power_comparison (l : Context V C R g e k) (c : Collection V)
    (ha : a ∈ V) (hq : Q ∈ V) (hO : O ∈ V) (oldPower : FullSubsets V a O)
    (bij : SetBijection V Q O) (hd : D ∈ V) (cart : Cartesian a C D)
    (small : SetAtMost V D a)
    (hs : S ∈ byNames V C g) (newPower : FullSubsets (byNames V C g) a S) :
    SetAtMost (byNames V C g) S Q ∧ SetAtMost (byNames V C g) Q S := by
  have old := PSet.subset_iff.mp (old_included l.d c l.c l.gen)
  obtain ⟨H,hh,b⟩ := l.d.power hd
  obtain ⟨f,hf,r,s,_⟩ := l.reading c ha hd cart hh b hs newPower
  have le := l.d.power_le ha hd hO hh oldPower b small
  obtain ⟨v,hv,w,u⟩ := le
  obtain ⟨t,ht,fn,sur,inj⟩ := bij
  constructor
  · have sh : SetAtMost (byNames V C g) S H := ⟨_,hf,fun _ hx => (r.2 _ hx).2,s⟩
    have ho : SetAtMost (byNames V C g) H O := ⟨_,old hv,w,u⟩
    have oq : SetAtMost (byNames V C g) O Q := ⟨_,old ht,fun _ hx => (fn.2 _ hx).2,sur⟩
    exact l.compose hs (old hO) (old hq) (l.compose hs (old hh) (old hO) sh ho) oq
  · obtain ⟨p,hp,m⟩ := l.d.product hO hq
    have fm : Formula V (fun z : Obj.{u} => ∃ x ∈ O, ∃ y ∈ Q, z.Equiv (pairSet x y) ∧
        pairSet y x ∈ t) := by ground_formula
    obtain ⟨j,hj,dj⟩ := l.d.sep hp _ fm
    have edge (x y) (he : pairSet x y ∈ j) : x ∈ O ∧ pairSet y x ∈ t := by
      obtain ⟨_,hx,_,_,e',hh'⟩ := ((dj _).mp he).2
      obtain ⟨ex,ey⟩ := groundPair_inj e'
      exact ⟨(PSet.Mem.congr_left ex).mpr hx,
        (PSet.Mem.congr_left (pairSet_congr ey ex)).mpr hh'⟩
    refine ⟨_,old hj,fun x _ y hy z hz e₁ e₂ =>
      inj x (edge _ _ e₁).1 _ hy _ hz (edge _ _ e₁).2 (edge _ _ e₂).2,?_⟩
    intro y hy
    obtain ⟨x,hx,h⟩ := (fn.2 _ hy).1
    have xv := l.d.trans hO hx
    exact ⟨x,(newPower _ (old xv)).mpr ((oldPower _ xv).mp hx),
      (dj _).mpr ⟨(m _).mpr ⟨_,hx,_,hy,.refl _⟩,_,hx,_,hy,.refl _,h⟩⟩

end IU1794.Extension.Internal.Ordinary.Total
end
