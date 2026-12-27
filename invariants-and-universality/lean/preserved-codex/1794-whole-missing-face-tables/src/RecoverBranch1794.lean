import RealizeTable1794

/-! Recover the original subset of K as the union of compatible stamps from one bounded set of possible output colors. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1632
variable {I : Type (u+1)} [Nontrivial I] {X : I → Type (u+1)} {s₀ : Spaces.{u}}
variable {A U G L : Obj.{u}}

omit [Nontrivial I] in
theorem LowAt.bound {x : Tuple X} (h : LowAt K Z i X x)
    (fn : SetFunction (keys (TaggedFace X)) K Z)
    (r : SetFunction (keys I) K t) (m : Matches X K Z t x) : Box (keys I) i t := by
  intro z hz
  obtain ⟨_,ha,_,hb,e'⟩ := r.1 _ hz
  obtain ⟨j,ej⟩ := ((keys_enum _).all _).mp ha
  obtain ⟨_,hy,v,a⟩ := h j
  obtain ⟨_,hc,u,w⟩ := m j
  have ey := (fn.2 _ ((keys_enum _).inside _)).2 _ hc _ hy u v
  have eb := (r.2 _ ((keys_enum _).inside j)).2 _ hb _ hc
    ((PSet.Mem.congr_left (pairSet_congr ej (.refl _))).mp ((PSet.Mem.congr_left e').mp hz)) w
  exact ⟨_,ha,_,(PSet.Mem.congr_left (eb.trans ey)).mpr a,e'⟩

def SafeStamp (K M b z : Obj.{u}) := ∀ x ∈ K, pairSet M x ∈ z → x ∈ b

set_option maxHeartbeats 1500000 in
theorem Ground.recover (d : Ground V) (s : SingularData V K M)
    (c : ColorBook V K M G Z U) (hc : C ∈ V) (hi : keys I ∈ V)
    (ha : s₀.args ∈ V) (args : ∀ t, t ∈ s₀.args ↔ SetFunction (keys I) K t)
    (hb : b ∈ V) (hj : j ∈ V) (cut : i ∈ K) (ht : t ∈ V)
    (w : SetFunction (keys (sites X)) M W)
    (f : SetFunction (keys (TaggedFace X)) K F) (high : HighSlice K M F W i X)
    (read : PossibleRead C K j A H t F X s₀) (table : BranchTable X s₀ K M G Z U W b H A) :
    ∃ S ∈ V, S ⊆ K ∧ (∀ y ∈ S, BoxImage C (keys I) s₀.args j i t y) ∧ UnionCode K Z U M S b := by
  have hk := s.ground
  have mv := d.trans hk s.short
  have iv := d.trans hk cut
  have hz := c.codes
  have hu := c.graph
  let good (y : Obj.{u}) := BoxImage C (keys I) s₀.args j i t y ∧
    ∃ z ∈ Z, pairSet z y ∈ U ∧ SafeStamp K M b z
  have fm : Formula V good := by unfold good BoxImage Box tag3 SafeStamp; ground_formula
  obtain ⟨S,hs,r⟩ := d.sep hk _ fm
  refine ⟨_,hs,PSet.subset_iff.mpr fun _ h => ((r _).mp h).1,fun _ h => ((r _).mp h).2.1,
    fun x hx => ?_⟩
  constructor
  · intro xb
    obtain ⟨_,hm,_,hy,mv',xy⟩ := c.starts.2 _ hx
    obtain ⟨z,y,ym,pt,lt',low⟩ := high _ hm
    obtain ⟨_,yk,⟨_,ym',pt',l,hl,stamp,e⟩,_,hr,ar,yr⟩ := table z
    obtain ⟨_,ha',mt,r₁⟩ := read z
    have box := low.bound f ((args _).mp ha') mt
    have eq := (w.2 _ ((keys_enum _).inside (coord X z))).2 _ ym _ ym' pt pt'
    have xl := (stamp.2 _ hx).mpr ⟨xb,_,(PSet.Mem.congr_right eq).mp lt',_,hy,mv',xy⟩
    have image := r₁ _ hr ar _ yk yr
    have safe : SafeStamp K M b l := fun _ h m => ((stamp.2 _ h).mp m).1
    exact ⟨_,hl,_,(r _).mpr ⟨yk,⟨_,ha',box,image⟩,_,hl,e,safe⟩,e,xl⟩
  · rintro ⟨_,h₁,_,h₂,m,n⟩
    obtain ⟨_,hy,e',safe⟩ := ((r _).mp h₂).2.2
    have eq := c.inj _ ((r _).mp h₂).1 _ h₁ _ hy m e'
    exact safe _ hx ((PSet.Mem.congr_right eq).mp n)

end IU1794.Extension.Internal.Ordinary.Total
end
