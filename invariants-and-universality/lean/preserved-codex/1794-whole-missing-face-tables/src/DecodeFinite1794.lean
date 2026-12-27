import FiniteCodes1794

/-! Every internally finite consistent graph produces an actual Add condition. The domain-size proof takes place on the literal graph of the condition. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1637Cohen
variable {κ : Cardinal.{u+1}} {O : Obj.{u}} {k : Add κ → Obj.{u}}
  {v : Carrier κ → Obj.{u}} {w : Carrier ℵ₀ × Bool → Obj.{u}}
variable {N : Obj.{u}}

theorem consistent_key (a : Enumeration K v) (b : Enumeration omegaCode w) (c : SamePlace W w)
    (p : Add κ) : ConsistentBits K W (graphKey v w p) := by
  intro i hi x hx y hy r t s
  obtain ⟨i',ei⟩ := (a.all _).mp hi
  obtain ⟨⟨n,k⟩,ex⟩ := (b.all _).mp hx
  obtain ⟨⟨m,l⟩,ey⟩ := (b.all _).mp hy
  have h : n = m := (c _ _).mp ((PSet.Mem.congr_left (pairSet_congr ex ey)).mp r)
  subst m
  have z : k = l := p.functional
    ((graph_bit a b p i' n k).mp ((PSet.Mem.congr_left (pairSet_congr ei ex)).mp t))
    ((graph_bit a b p i' n l).mp ((PSet.Mem.congr_left (pairSet_congr ei ey)).mp s))
  subst l
  exact ex.trans ey.symm

theorem decode_finite (a : Enumeration K v) (b : Enumeration omegaCode w) (c : SamePlace W w)
    (pr : Cartesian K omegaCode T) (sub : x ⊆ T)
    (h : FiniteList T N x) (s : ConsistentBits K W x) : x ∈ finiteConditions v w := by
  let S := {r : (Carrier κ × Carrier ℵ₀) × Bool | codedEntry v w r ∈ x}
  obtain ⟨n,hn,G,_,u,t⟩ := h
  obtain ⟨I,_,f,m⟩ := finite_level hn
  have idx (p : S) : ∃ i, pairSet (f i) (codedEntry v w p.val) ∈ G := by
    obtain ⟨_,hi,r⟩ := t _ p.property
    obtain ⟨_,e⟩ := (m.all _).mp hi
    exact ⟨_,(PSet.Mem.congr_left (pairSet_congr e (.refl _))).mp r⟩
  choose j hj using idx
  have inj : Function.Injective j := by
    intro p q e
    exact Subtype.ext (codedEntry_inj a b (u _ (m.inside (j p)) _
      (PSet.subset_iff.mp sub p.property) _ (PSet.subset_iff.mp sub q.property)
      (hj p) (by rw [e];exact hj q)))
  have finite : S.Finite := Set.finite_coe_iff.mp (Finite.of_injective j inj)
  have small : #(Prod.fst '' S) < ℵ₀ := by
    let : Finite (Prod.fst '' S) := Set.finite_coe_iff.mpr (finite.image _)
    exact mk_lt_aleph0
  have fn : ∀ {i k l}, (i,k) ∈ S → (i,l) ∈ S → k = l := by
    rintro ⟨i,n⟩ k l hk hl
    exact (Prod.mk.inj (b.inj (n,k) (n,l) (s _ (a.inside i) _ (b.inside _)
      _ (b.inside _) ((c _ _).mpr rfl) hk hl))).2
  let p : Add κ := ⟨S,fn,small⟩
  refine PSet.mem_def.mpr ⟨p,PSet.Mem.ext fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨_,hi,_,hy,e⟩ := (pr _).mp (PSet.subset_iff.mp sub hz)
    obtain ⟨i,ei⟩ := (a.all _).mp hi
    obtain ⟨⟨r,l⟩,ey⟩ := (b.all _).mp hy
    have eq := e.trans (pairSet_congr ei ey)
    exact PSet.mem_def.mpr ⟨⟨((i,r),l),(PSet.Mem.congr_left eq).mp hz⟩,eq⟩
  · intro hz
    obtain ⟨r,er⟩ := PSet.mem_def.mp hz
    exact (PSet.Mem.congr_left er).mpr r.property

end IU1794.Extension.Internal.Ordinary.Total
end
