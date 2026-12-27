import CohenCells1794

/-! The ground cardinal bound on the actual Cohen order and a bounded test for finite levels. -/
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

def Lists (K O H T z p : Obj.{u}) := ∀ a ∈ T, a ∈ z ↔ Cell K O H p a

theorem CohenBits.condition_size (c : CohenBits V K O H k v w) (d : Ground V)
    (s : SingularData V K M) (q : GroundPower V K Q) (ho : O ∈ K)
    (hc : C ∈ V) (o : OrderCode C R k) : SetAtMost V C K := by
  have hk := s.ground
  have hv := d.trans hk ho
  have hh := c.data
  obtain ⟨T,ht,prod⟩ := d.product hv hk
  obtain ⟨A,ha,p⟩ := d.power ht
  obtain ⟨_,hl,l⟩ := d.graph_order s q ho ht prod ha p
  obtain ⟨Z,hz,u,m⟩ := d.bounded_graphs s ho ha hl l
  refine d.compose hc hz hk ?_ m
  apply d.map_bound hz hc (Lists K O H T)
  · unfold Binary Lists Cell tag3
    simp only [iff_iff_implies_and_implies]
    ground_formula
  · intro z a z' b ez e t
    simpa only [Lists,Cell,tag3,PSet.Mem.congr_right ez,
      PSet.Mem.congr_left (pairSet_congr (.refl _) e)] using t
  · intro z _ a h b h' f f'
    obtain ⟨i,ei⟩ := (o.carrier _).mp h
    obtain ⟨j,ej⟩ := (o.carrier _).mp h'
    suffices i = j by subst j; exact ei.trans ej.symm
    apply c.cell_inj
    intro x
    have sub (a) (t : Cell K O H a x) : x ∈ T := by
      obtain ⟨_,hy,_,hn,e,_⟩ := t
      exact (prod _).mpr ⟨_,hn,_,hy,e⟩
    have eq : Cell K O H a x ↔ Cell K O H b x :=
      ⟨fun t => (f' _ (sub _ t)).mp ((f _ (sub _ t)).mpr t),
        fun t => (f _ (sub _ t)).mp ((f' _ (sub _ t)).mpr t)⟩
    simpa only [Cell,tag3,PSet.Mem.congr_left (pairSet_congr (.refl _) ei),
      PSet.Mem.congr_left (pairSet_congr (.refl _) ej)] using eq
  · intro a h
    obtain ⟨i,ei⟩ := (o.carrier _).mp h
    obtain ⟨Y,hy,t,b⟩ := c.cell_graph d s ho i
    have sub : Y ⊆ T := by
      apply PSet.subset_iff.mpr
      intro z h
      obtain ⟨_,hx,_,hn,e,_⟩ := (t z).mp h
      exact (prod _).mpr ⟨_,hn,_,hx,e⟩
    refine ⟨_,(u _).mpr ⟨(p _ hy).mpr sub,b⟩,fun z _ => ?_⟩
    simpa only [Cell,tag3,PSet.Mem.congr_left (pairSet_congr (.refl _) ei)] using t z

def Level (K O H T N n p : Obj.{u}) :=
  ∃ f ∈ N, SingleOn n T f ∧ ∀ z ∈ T, Cell K O H p z → ∃ i ∈ n, pairSet i z ∈ f

structure LevelPool (V O K T A N : Obj.{u}) : Prop where
  entries : T ∈ V
  prod : Cartesian O K T
  pairs : A ∈ V
  pair : Cartesian O T A
  inside : N ∈ V
  power : FullSubsets V A N

theorem Ground.level_pool (d : Ground V) (ho : O ∈ V) (hk : K ∈ V) :
    ∃ T A N, LevelPool V O K T A N := by
  obtain ⟨_,ht,r⟩ := d.product ho hk
  obtain ⟨_,ha,m⟩ := d.product ho ht
  obtain ⟨_,hn,p⟩ := d.power ha
  exact ⟨_,_,_,ht,r,ha,m,hn,p⟩

end IU1794.Extension.Internal.Ordinary.Total
end
