import CodedDecision1794

/-! The ground height argument for internal tuple keys and their actual coded incidence relation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}
open IU1632
variable {I : Type (u+1)} {X : I → Type (u+1)} {s₀ : Spaces.{u}}
variable {l₀ : Coordinates X}
def Coordinates.noMajorant (l₀ : Coordinates X) (V M W : Obj.{u})  :=
  ∀ h ∈ V, SetFunction l₀.ports M h →
    ∃ x : Tuple X, ∃ y ∈ M, pairSet (l₀.site x) y ∈ W ∧
      ∀ i : I, ∃ z ∈ y, pairSet (l₀.face (tag X x i)) z ∈ h

def Coordinates.lowAt (l₀ : Coordinates X) (K Z i : Obj.{u})  (x : Tuple X) :=
  ∀ j : I, ∃ b ∈ K, pairSet (l₀.face (tag X x j)) b ∈ Z ∧ b ∈ i

def Coordinates.unboundedAt (l₀ : Coordinates X) (K M Z W i : Obj.{u})  :=
  ∀ r ∈ M, ∃ x : Tuple X, ∃ y ∈ M, pairSet (l₀.site x) y ∈ W ∧
    r ∈ y ∧ l₀.lowAt K Z i x


theorem coded_weak_iff (x : Tuple X) : WeakSite K (keys I) l₀.ports l₀.edges
    Z b (l₀.site x) ↔
    ∀ j : I, ∃ y ∈ K, pairSet (l₀.face (tag X x j)) y ∈ Z ∧ (y ∈ b ∨ y.Equiv b) := by
  constructor
  · intro h j
    obtain ⟨_,_,m,_,hy,t,e'⟩ := h _ ((keys_enum _).inside j)
    exact ⟨_,hy,(PSet.Mem.congr_left (pairSet_congr ((l₀.edge x j _).mp m)
      (.refl _))).mp t,e'⟩
  · intro h j hj
    obtain ⟨i,ei⟩ := ((keys_enum _).all _).mp hj
    exact ⟨_,l₀.port.inside (tag X x i),(PSet.Mem.congr_left
      (pairSet_congr (pairSet_congr (.refl _) ei) (.refl _))).mpr
      ((l₀.edge x i _).mpr (.refl _)),h i⟩

theorem SingularData.coded_local_bound (s : SingularData V K M)
    (fn : SetFunction l₀.ports K Z)
    (bad : ¬∃ i ∈ K, l₀.unboundedAt K M Z W i) (ht : t ∈ l₀.ports) :
    ∃ r ∈ M, LocalBound K M (keys I) l₀.ports l₀.edges Z W l₀.nodes t r := by
  obtain ⟨b,hb,m⟩ := (fn.2 _ ht).1
  obtain ⟨i,hi,bi⟩ := s.up hb
  have h : ¬l₀.unboundedAt K M Z W i := fun u => bad ⟨_,hi,u⟩
  obtain ⟨r,u⟩ := not_forall.mp h
  obtain ⟨hr,v⟩ := Classical.not_imp.mp u
  refine ⟨_,hr,_,hb,m,fun z hz y hy a l ry => ?_⟩
  obtain ⟨x,ex⟩ := (l₀.node.all _).mp hz
  have t' : WeakSite K (keys I) l₀.ports l₀.edges Z b (l₀.site x) := by
    simpa only [WeakSite,tag3,PSet.Mem.congr_left (pairSet_congr
      (pairSet_congr ex (.refl _)) (.refl _))] using l
  refine v ⟨x,_,hy,(PSet.Mem.congr_left (pairSet_congr ex (.refl _))).mp a,ry,fun j => ?_⟩
  obtain ⟨_,hc,n,e'⟩ := (coded_weak_iff (l₀ := l₀) _).mp t' j
  exact ⟨_,hc,n,e'.elim (fun h => (s.ordinal.element hi).trans bi h)
    (fun he => (PSet.Mem.congr_left he).mpr bi)⟩


set_option maxHeartbeats 1700000 in
theorem Ground.coded_high_slice [Nonempty I] [Finite I] (d : Ground V) (s : SingularData V K M)
    (hi : keys I ∈ V) (ht : l₀.ports ∈ V)
    (hx : l₀.nodes ∈ V) (he : l₀.edges ∈ V)
    (hw : W ∈ V) (unb : l₀.noMajorant V M W)
    (hz : Z ∈ V) (fn : SetFunction l₀.ports K Z) :
    ∃ i ∈ K, l₀.unboundedAt K M Z W i := by
  by_contra bad
  have hk := s.ground
  have hm := d.trans hk s.short
  let m := LocalBound K M (keys I) l₀.ports l₀.edges Z W l₀.nodes
  have fm : Binary V m := by unfold Binary m LocalBound WeakSite tag3; ground_formula
  have ex : Compatible m := by
    intro x y z w ex ey h
    simpa only [m,LocalBound,PSet.Mem.congr_left (pairSet_congr ex (.refl _)),
      PSet.Mem.congr_left ey] using h
  obtain ⟨F,hf,_,r⟩ := d.relation ht hm m fm ex
  have all (z) (h : z ∈ l₀.ports) : ∃ y ∈ M, pairSet z y ∈ F := by
    obtain ⟨_,hy,t⟩ := s.coded_local_bound fn bad h
    exact ⟨_,hy,(r _ h _ hy).mpr t⟩
  obtain ⟨_,ha,u,sub⟩ := d.first_values ht hm (s.ordinal.element s.short) hf all
  obtain ⟨x,y,hy,t,p⟩ := unb _ ha u
  choose a h₁ h₂ using fun j => (fn.2 _ (l₀.port.inside (tag X x j))).1
  obtain ⟨j,max'⟩ := s.ordinal.finite_max a h₁
  obtain ⟨_,by',e'⟩ := p j
  have bM := (s.ordinal.element s.short).trans hy by'
  have mem := l₀.port.inside (tag X x j)
  obtain ⟨_,hb,l,c⟩ := (r _ mem _ bM).mp (sub _ e')
  have eq := (fn.2 _ mem).2 _ (h₁ j) _ hb (h₂ j) l
  exact c _ (l₀.node.inside _) _ hy t ((coded_weak_iff x).mpr fun i =>
    ⟨_,h₁ i,h₂ i,(max' i).move (.refl _) eq⟩) by'



end IU1794.Extension.Internal.Ordinary.Total
end
