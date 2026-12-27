import UniformCut1794

/-! A bounded trace of decisions determines the literal regular-open partition by density, including its zero entries. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
variable {G : Obj.{u}}

def Traces (C R K E a z F : Obj.{u}) :=
  (∀ j ∈ K, pairSet a j ∈ z → ∀ q ∈ C, ∀ y ∈ K, pairSet j (pairSet q y) ∈ E → pairSet q y ∈ F) ∧
  ∀ p ∈ C, (∃ y ∈ K, pairSet p y ∈ F) →
    ∃ j ∈ K, pairSet a j ∈ z ∧ ∃ q ∈ C, ∃ y ∈ K, pairSet j (pairSet q y) ∈ E ∧
      ∃ r ∈ C, pairSet r p ∈ R ∧ pairSet r q ∈ R

theorem trace_sub
    (f : Partition C R K F) (h : Partition C R K G)
    (t : Traces C R K E a z F) (t' : Traces C R K E a z G) : F ⊆ G := by
  apply PSet.subset_iff.mpr
  intro x hx
  obtain ⟨p,hp,y,hy,eq⟩ := f.1 _ hx
  apply (PSet.Mem.congr_left eq).mpr
  apply h.2.2 _ hp _ hy
  intro q hq le
  have m := f.2.1.2.1 _ hp _ hy ((PSet.Mem.congr_left eq).mp hx) _ hq le
  obtain ⟨j,hj,u,b,hb,w,hw,e',r,hr,rq,rb⟩ := t.2 _ hq ⟨_,hy,m⟩
  have fm := f.2.1.2.1 _ hb _ hw (t.1 _ hj u _ hb _ hw e') _ hr rb
  have gm := h.2.1.2.1 _ hb _ hw (t'.1 _ hj u _ hb _ hw e') _ hr rb
  have ey := f.2.1.1 _ hr _ hw _ hy fm (f.2.1.2.1 _ hq _ hy m _ hr rq)
  exact ⟨_,hr,rq,(PSet.Mem.congr_left (pairSet_congr (.refl _) ey)).mp gm⟩

theorem Ground.decision_trace (d : Ground V) (hc : C ∈ V) (hk : K ∈ V)
    (ord : OrdinalDomain K) (hi : i ∈ K) (ha : a ∈ b) (hb : b ∈ K)
    (ht : T ∈ V) (prod : Cartesian b K T) (he : E ∈ V)
    (one : ∀ j ∈ K, ∀ p ∈ C, ∀ y ∈ K, ∀ q ∈ C, ∀ w ∈ K,
      pairSet j (pairSet p y) ∈ E → pairSet j (pairSet q w) ∈ E → (pairSet p y).Equiv (pairSet q w))
    (hf : F ∈ V)
    (cut : ∀ p ∈ C, (∃ y ∈ K, pairSet p y ∈ F) → MeetsDecision C R K E F i p) :
    ∃ z ∈ V, z ⊆ T ∧ Box b i z ∧ Traces C R K E a z F := by
  have av := d.trans (d.trans hk hb) ha
  have iv := d.trans hk hi
  have fm : Formula V (fun z : Obj.{u} => ∃ j ∈ i, z.Equiv (pairSet a j) ∧
      ∃ q ∈ C, ∃ y ∈ K, pairSet j (pairSet q y) ∈ E ∧ pairSet q y ∈ F) := by ground_formula
  obtain ⟨z,hz,m⟩ := d.sep ht _ fm
  refine ⟨_,hz,PSet.subset_iff.mpr fun _ h => ((m _).mp h).1,?_,?_,?_⟩
  · intro w hw
    obtain ⟨_,hj,u,_⟩ := ((m _).mp hw).2
    exact ⟨_,ha,_,hj,u⟩
  · intro j hj h q hq y hy e'
    obtain ⟨_,_,u,_,hp,_,hw,s,t⟩ := ((m _).mp h).2
    have r := one _ hj _ hp _ hw _ hq _ hy
      ((PSet.Mem.congr_left (pairSet_congr (groundPair_inj u).2 (.refl _))).mpr s) e'
    exact (PSet.Mem.congr_left r).mp t
  · intro p hp a'
    obtain ⟨_,hj,_,hq,_,hy,e',t,u⟩ := cut _ hp a'
    have jk := ord.trans hi hj
    exact ⟨_,jk,(m _).mpr ⟨(prod _).mpr ⟨_,ha,_,jk,.refl _⟩,_,hj,.refl _,_,hq,_,hy,e',t⟩,
      _,hq,_,hy,e',u⟩

end IU1794.Extension.Internal.Ordinary.Total
end
