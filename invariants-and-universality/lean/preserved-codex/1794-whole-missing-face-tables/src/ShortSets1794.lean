import ArrayDecision1794

/-! Closure under products and internal powers of sets of ground size strictly below the strong limit. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

def Short (V K a : Obj.{u}) := ∃ i ∈ K, SetAtMost V a i

theorem Ground.self_le (d : Ground V) (ha : a ∈ V) : SetAtMost V a a :=
  d.inclusion ha ha (PSet.subset_iff.mpr fun _ h => h)

theorem Short.down (h : Short V K b) (d : Ground V) (hk : K ∈ V)
    (ha : a ∈ V) (hb : b ∈ V) (le : SetAtMost V a b) : Short V K a := by
  obtain ⟨_,hi,u⟩ := h
  exact ⟨_,hi,d.compose ha hb (d.trans hk hi) le u⟩

theorem SingularData.member_short (s : SingularData V K M) (d : Ground V) (ha : a ∈ K) :
    Short V K a := ⟨_,ha,d.self_le (d.trans s.ground ha)⟩

theorem SingularData.multiply (s : SingularData V K M) (d : Ground V)
    (ha : a ∈ V) (hb : b ∈ V) (h : Short V K a) (t : Short V K b)
    (ht : T ∈ V) (pr : Cartesian a b T) : Short V K T := by
  obtain ⟨_,hi,u⟩ := h
  obtain ⟨_,hj,v⟩ := t
  have iv := d.trans s.ground hi
  have jv := d.trans s.ground hj
  obtain ⟨_,hp,r⟩ := d.product iv jv
  have m : Short V K _ := d.short_product s.ordinal s.ground s.limit hi hj hp r
  exact m.down d s.ground ht hp (d.cart_le ha hb iv jv ht hp pr r u v)

theorem SingularData.powers (s : SingularData V K M) (d : Ground V)
    (ha : a ∈ V) (h : Short V K a) (hs : S ∈ V) (p : FullSubsets V a S) :
    Short V K S := by
  obtain ⟨_,hi,u⟩ := h
  obtain ⟨_,ht,v,m⟩ := s.limit _ hi
  exact Short.down m d s.ground hs ht (d.power_le (d.trans s.ground hi) ha ht hs v p u)

theorem SingularData.finite_short {I : Type (u+1)} [Finite I] {v : I → Obj.{u}}
    (s : SingularData V K M) (d : Ground V) (ho : omegaCode ∈ K) (ha : a ∈ V)
    (e : Enumeration a v) : Short V K a := by
  obtain ⟨_,hi,w,t⟩ := level_of_finite I
  have ik := s.ordinal.trans ho hi
  obtain ⟨_,hf,u,r⟩ := d.graph_of_values (d.trans s.ground ik) ha t v e.inside
  refine ⟨_,ik,_,hf,fun _ hx => (u.2 _ hx).2,fun y hy => ?_⟩
  obtain ⟨i,ei⟩ := (e.all _).mp hy
  exact ⟨_,t.inside i,(PSet.Mem.congr_left (pairSet_congr (.refl _) ei)).mpr (r i)⟩

theorem Short.not_cover (h : Short V K a) (d : Ground V)
    (hk : K ∈ V) (init : SetInitial V K) (ha : a ∈ V) : ¬SetAtMost V K a := by
  obtain ⟨_,hi,t⟩ := h
  exact fun u => init _ hi (d.compose hk ha (d.trans hk hi) u t)

end IU1794.Extension.Internal.Ordinary.Total
end
