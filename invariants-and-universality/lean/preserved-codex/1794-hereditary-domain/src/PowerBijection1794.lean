import SwitchSet1794

/-! The full new power set is in bijection, by a graph in the extension,
with the ordinal representing the old power, when the old product fits. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

variable {Q O S D i : Obj.{u}}
namespace Context
variable (l : Context V C R g e k)
include l

theorem bijection (hq : Q ∈ byNames V C g) (hs : S ∈ byNames V C g)
    (d : OrdinalDomain Q) (hi : i ∈ byNames V C g)
    (fn : SetFunction Q S i)
    (inj : ∀ y ∈ S, ∀ x ∈ Q, ∀ z ∈ Q, pairSet x y ∈ i → pairSet z y ∈ i → x.Equiv z)
    (le : SetAtMost (byNames V C g) S Q) : SetBijection (byNames V C g) Q S := by
  obtain ⟨j,hj,u,v⟩ := le
  obtain ⟨A,ha,cl,max'⟩ := l.maximal hq hs hi hj
  obtain ⟨w,hw,t,m⟩ := l.switching hq hs hi hj ha
  refine ⟨w,hw,⟨t,fun x hx => ⟨?_,?_⟩⟩,?_,?_⟩
  · by_cases h : x ∈ A
    · obtain ⟨_,hy,f,_⟩ := cl x h
      exact ⟨_,hy,(m _ hx _ hy).mpr (.inl ⟨h,f⟩)⟩
    · obtain ⟨_,hy,f⟩ := (fn.2 _ hx).1
      exact ⟨_,hy,(m _ hx _ hy).mpr (.inr ⟨h,f⟩)⟩
  · intro y hy z hz e₁ e₂
    rcases (m _ hx _ hy).mp e₁ with c|c <;> rcases (m _ hx _ hz).mp e₂ with r|r
    · exact u _ hx _ hy _ hz c.2.1 r.2.1
    · exact (r.1 c.1).elim
    · exact (c.1 r.1).elim
    · exact (fn.2 _ hx).2 _ hy _ hz c.2 r.2
  · intro y hy
    by_cases h : ∃ z ∈ Q, z ∉ A ∧ pairSet z y ∈ i
    · obtain ⟨_,hz,t'⟩ := h
      exact ⟨_,hz,(m _ hz _ hy).mpr (.inr t')⟩
    obtain ⟨x,hx,f⟩ := d.first (v _ hy)
    have xa := max' _ hx _ hy f (fun _ hz he => by
      by_contra hn
      exact h ⟨_,hz,hn,he⟩)
    exact ⟨_,hx,(m _ hx _ hy).mpr (.inl ⟨xa,f⟩)⟩
  · intro y hy x hx z hz ex ez
    have aux (x z) (hx : x ∈ Q) (hz : z ∈ Q) (h : x ∈ A ∧ First j x y)
        (h' : z ∉ A ∧ pairSet z y ∈ i) : False := by
      obtain ⟨s,hs,f,r⟩ := cl _ h.1
      have ey := u _ hx _ hy _ hs h.2.1 f.1
      exact h'.1 (r _ hz ((PSet.Mem.congr_left (pairSet_congr (.refl _) ey)).mp h'.2))
    rcases (m _ hx _ hy).mp ex with c|c <;> rcases (m _ hz _ hy).mp ez with r|r
    · exact d.unique hx hz c.2 r.2
    · exact (aux x z hx hz c r).elim
    · exact (aux z x hz hx r c).elim
    · exact inj _ hy _ hx _ hz c.2 r.2

theorem power_bijection (c : Collection V) (ha : a ∈ V) (hq : Q ∈ V)
    (d : OrdinalDomain Q) (hO : O ∈ V) (oldPower : FullSubsets V a O)
    (bij : SetBijection V Q O) (hd : D ∈ V) (cart : Cartesian a C D)
    (small : SetAtMost V D a)
    (hs : S ∈ byNames V C g) (newPower : FullSubsets (byNames V C g) a S) :
    SetBijection (byNames V C g) Q S := by
  have le := (l.power_comparison c ha hq hO oldPower bij hd cart small hs newPower).1
  have old := PSet.subset_iff.mp (old_included l.d c l.c l.gen)
  obtain ⟨i,hi,fn,_,inj⟩ := bij
  have sub : O ⊆ S := PSet.subset_iff.mpr fun y hy =>
    (newPower _ (old (l.d.trans hO hy))).mpr ((oldPower _ (l.d.trans hO hy)).mp hy)
  refine l.bijection (old hq) hs d (old hi) (widen sub fn) ?_ le
  intro y _ x hx z hz e₁ e₂
  obtain ⟨_,_,_,hy,e'⟩ := fn.1 _ e₁
  exact inj _ ((PSet.Mem.congr_left (groundPair_inj e').2).mpr hy) _ hx _ hz e₁ e₂

end Context

end IU1794.Extension.Internal.Ordinary.Total
end
