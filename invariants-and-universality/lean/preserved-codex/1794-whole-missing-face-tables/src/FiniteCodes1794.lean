import ColumnTwins1794

/-! Internal finite functional graphs on the bit positions. Forward conversion of every condition, including the empty condition. -/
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
variable {A N : Obj.{u}}

def FiniteList (T N x : Obj.{u}) :=
  ∃ n ∈ omegaCode, ∃ f ∈ N, SingleOn n T f ∧ ∀ z ∈ x, ∃ i ∈ n, pairSet i z ∈ f

def ConsistentBits (K W x : Obj.{u}) :=
  ∀ i ∈ K, ∀ a ∈ omegaCode, ∀ b ∈ omegaCode, pairSet a b ∈ W →
    pairSet i a ∈ x → pairSet i b ∈ x → a.Equiv b

def codedEntry (v : Carrier κ → Obj.{u}) (w : Carrier ℵ₀ × Bool → Obj.{u})
    (t : (Carrier κ × Carrier ℵ₀) × Bool) := pairSet (v t.1.1) (w (t.1.2,t.2))

theorem codedEntry_inj {r s : (Carrier κ × Carrier ℵ₀) × Bool}
    (a : Enumeration K v) (b : Enumeration omegaCode w)
    (e : (codedEntry v w r).Equiv (codedEntry v w s)) : r = s := by
  obtain ⟨ex,ey⟩ := groundPair_inj e
  obtain ⟨en,ez⟩ := Prod.mk.inj (b.inj _ _ ey)
  exact Prod.ext (Prod.ext (a.inj _ _ ex) en) ez

theorem Ground.finite_code (d : Ground V) (hk : K ∈ V) (ho : omegaCode ∈ V)
    (a : Enumeration K v) (b : Enumeration omegaCode w)
    (ht : T ∈ V) (pr : Cartesian K omegaCode T) (pa : Cartesian omegaCode T A)
    (pn : FullSubsets V A N) (p : Add κ) :
    graphKey v w p ∈ V ∧ graphKey v w p ⊆ T ∧ FiniteList T N (graphKey v w p) := by
  let := (add_finite p).fintype
  let g' := fun r : p.graph => codedEntry v w r.val
  have inc (r : p.graph) : g' r ∈ T := (pr _).mpr
    ⟨_,a.inside r.val.1.1,_,b.inside (r.val.1.2,r.val.2),.refl _⟩
  have mem (z) : z ∈ graphKey v w p ↔ ∃ r, z.Equiv (g' r) := PSet.mem_def
  obtain ⟨_,hz,m⟩ := d.finite_graph hk p.graph g' (fun r => d.trans ht (inc r))
  obtain ⟨_,hi,f,t⟩ := level_of_finite p.graph
  obtain ⟨F,hf,u,all⟩ := d.graph_of_values (d.trans ho hi) ht t g' inc
  have sub : F ⊆ A := PSet.subset_iff.mpr (by
    intro z h
    obtain ⟨_,hj,_,hy,e⟩ := u.1 _ h
    exact (pa _).mpr ⟨_,omega_ord.trans hi hj,_,hy,e⟩)
  refine ⟨(PSet.Mem.congr_left (PSet.Mem.ext fun z => (mem z).trans (m z).symm)).mpr hz,
    PSet.subset_iff.mpr ?_,_,hi,_,(pn _ hf).mpr sub,fun _ hx => (u.2 _ hx).2,?_⟩
  · intro z h
    obtain ⟨r,e⟩ := (mem z).mp h
    exact (PSet.Mem.congr_left e).mpr (inc r)
  · intro z h
    obtain ⟨r,e⟩ := (mem z).mp h
    exact ⟨_,t.inside r,(PSet.Mem.congr_left (pairSet_congr (.refl _) e)).mpr (all r)⟩

end IU1794.Extension.Internal.Ordinary.Total
end
