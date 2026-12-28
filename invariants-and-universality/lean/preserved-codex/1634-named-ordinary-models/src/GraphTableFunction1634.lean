import GraphTableName1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {b S C L R H x y z p q : ZFSet.{u}}

structure CodingFrame (M b S C L R : ZFSet.{u}) : Prop where
  words : Sequences M omega b S
  colors : RealPalette b C
  first : Injects (prod b S) b L
  second : Injects (prod b b) b R

variable (a : CodingFrame M b S C L R)
include a

theorem CodingFrame.unique (u : MatchesWord M b omega S C L R H p x)
    (v : MatchesWord M b omega S C L R H p y) : x = y := by
  obtain ⟨_,_,_,_,rfl,i,_,s,w,j,k,_,t,_,r,h,_,z,d,_,m,e⟩ := u
  obtain ⟨_,_,_,_,eq,_,_,_,_,j',_,_,_,_,r',_,_,z',f,_,n,g⟩ := v
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (a.first.2 _ _ _ j' j)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (a.second.2 _ _ _ r' r)
  obtain rfl := tag_unique z' z
  have same (n) (l : n ∈ omega) : n ∈ d ↔ n ∈ f := by
    have s' := ((a.words.2 _).mp w).2
    obtain ⟨i,v,_⟩ := s'.2 n l
    have b' := (pair_mem_prod.mp (s'.1 v)).2
    exact (e n l i b' v).symm.trans (g n l i b' v)
  have eq : d = f := ZFSet.ext fun _ => ⟨fun h => (same _ (a.colors.small m h)).mp h,
    fun h => (same _ (a.colors.small n h)).mpr h⟩
  exact a.colors.inj m (eq.symm ▸ n)

theorem CodingFrame.table_function (z : ∅ ∈ b) :
    IsFunc (prod b b) b (TableFromGraph M b S C L R H) := by
  unfold TableFromGraph
  refine ⟨fun _ t => (mem_sep.mp t).1,?_⟩
  intro p i
  by_cases e : ∃ x ∈ b, MatchesWord M b omega S C L R H p x
  · obtain ⟨x,l,u⟩ := e
    exact ⟨_,rel_mem.mpr ⟨i,l,.inl u⟩,fun y v => a.unique ((rel_mem.mp v).2.2.resolve_right
      (fun k => k.2 ⟨_,l,u⟩)) u⟩
  refine ⟨_,rel_mem.mpr ⟨i,z,.inr ⟨rfl,e⟩⟩,?_⟩
  intro y l
  obtain ⟨_,m,t⟩ := rel_mem.mp l
  exact (t.resolve_left (fun k => e ⟨_,m,k⟩)).1

theorem CodingFrame.table_hit (q : p ∈ prod b b) (i : x ∈ b)
    (h : MatchesWord M b omega S C L R H p x) :
    ∀ z, x = z ↔ pair p z ∈ TableFromGraph M b S C L R H := by
  intro z
  exact ⟨fun k => k ▸ rel_mem.mpr ⟨q,i,.inl h⟩,fun m =>
    a.unique h ((rel_mem.mp m).2.2.resolve_right (fun t => t.2 ⟨_,i,h⟩))⟩

end IU1634.Internal
