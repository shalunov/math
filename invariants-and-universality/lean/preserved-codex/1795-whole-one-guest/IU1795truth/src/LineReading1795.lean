import RealPredicates1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Forcing
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary IU1795.Ordinary.Fourth IU1795.Ordinary.Weight
open IU1795.Ordinary.Normalize IU1795.Ordinary.Cauchy IU1795.Ordinary.Scalar
open IU1795.Ordinary.Banach IU1795.Ordinary.Density
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O : S.{u}}

variable {s : Scene M B} {a b c i j k z f X e m r o D Z K T : S.{u}}
  {d g : Weight.Raw.{u}}
set_option maxHeartbeats 1600000

variable {L : Line s.V s.N X} (ops : Operations L)

/- Recover the rational comparison object in the very same carrier, by
pulling back the order along the actual rational-value graph. -/
include ops in
theorem rationalComparison (c : Frame s.V s.m) : ∃ R, RationalOrder s.V s.N R := by
  have d : Relation c (fun i j => ∃ a ∈ X, pairSet i a ∈ ops.rational ∧
      ∃ b ∈ X, pairSet j b ∈ ops.rational ∧ pairSet a b ∈ ops.order) :=
    fun i j => (con c L.inside).some (((con c ops.rationalIn).edge i.wk (var c)).and
      ((con c L.inside).some (((con c ops.rationalIn).edge j.wk.wk (var c)).and
        ((con c ops.lt.1).edge (var c).wk (var c)))))
  obtain ⟨R,hr,w⟩ := d.collect L.omega L.omega
  refine ⟨_,L.omega,hr,fun i j p q hp hq => ?_⟩
  rw [PSet.Mem.congr_left (pairSet_congr hp hq),memberPair w]
  constructor
  · rintro ⟨_,_,a,_,u,b,_,v,z⟩
    have h := ((ops.lt.2 a b).mp z).2.2
    rw [ops.atRat p _ u,ops.atRat q _ v] at h
    exact Rat.cast_lt.mp h
  intro r
  obtain ⟨_,ha,u⟩ := (ops.fn.2 _ (ratIn s.N p)).1
  obtain ⟨_,hb,v⟩ := (ops.fn.2 _ (ratIn s.N q)).1
  exact ⟨ratIn s.N p,ratIn s.N q,_,ha,u,_,hb,v,(ops.lt.2 _ _).mpr
    ⟨ha,hb,by rw [ops.atRat p _ u,ops.atRat q _ v]; exact Rat.cast_lt.mpr r⟩⟩

theorem readLine (q : RationalOrder s.V s.N r) (R : Line s.V s.N X) :
    Here.line s X := by
  intro x hx
  rw [R.all x hx]
  constructor
  · rintro ⟨l,h⟩
    obtain ⟨⟨i,hi,ix⟩,⟨j,hj,nx⟩,step⟩ := rounded q h
    obtain ⟨u,y⟩ := enumRat s.N hi
    obtain ⟨v,z⟩ := enumRat s.N hj
    refine ⟨h.1,⟨u,(PSet.Mem.congr_left y).mp ix⟩,⟨v,fun t => nx
      ((PSet.Mem.congr_left z).mpr t)⟩,fun a => ?_⟩
    rw [show s.N.tick (enumeration a) = rat s.N a from rfl,step _ (ratIn s.N a)]
    constructor
    · rintro ⟨j,hj,hx,e⟩
      obtain ⟨b,hb⟩ := enumRat s.N hj
      exact ⟨b,(PSet.Mem.congr_left hb).mp hx,(q.read _ _ _ _ (.refl _) hb).mp e⟩
    rintro ⟨b,hb,e⟩
    exact ⟨_,ratIn s.N b,hb,(q.read _ _ _ _ (.refl _) (.refl _)).mpr e⟩
  rintro ⟨sub,⟨u,y⟩,⟨v,z⟩,step⟩
  refine Scalar.readCut q sub ⟨⟨_,ratIn s.N u,y⟩,⟨_,ratIn s.N v,z⟩,fun i hi => ?_⟩
  obtain ⟨a,ha⟩ := enumRat s.N hi
  rw [PSet.Mem.congr_left ha]
  refine (step a).trans ?_
  constructor
  · rintro ⟨b,hb,e⟩
    exact ⟨_,ratIn s.N b,hb,(q.read _ _ _ _ ha (.refl _)).mpr e⟩
  rintro ⟨j,hj,hx,e⟩
  obtain ⟨b,hb⟩ := enumRat s.N hj
  exact ⟨b,(PSet.Mem.congr_left hb).mp hx,(q.read _ _ _ _ ha hb).mp e⟩

theorem readSuprema : Here.suprema s X ops.order := by
  rintro A hA sub ⟨a,ha,_⟩ ⟨b,hb,l⟩
  have le {v : S.{u}} (hv : v ∈ X) {u : S.{u}} (hu : u ∈ X) :
      pairSet v u ∉ ops.order ↔ L.val u ≤ L.val v := by
    rw [ops.lt.2 v u,and_iff_right hv,and_iff_right hu,not_lt]
  obtain ⟨i,hi,up,least⟩ := ops.complete A hA sub ⟨_,ha⟩
    ⟨b,hb,fun _ h => (le hb (sub _ h)).mp (l _ h)⟩
  exact ⟨i,hi,fun _ h => (le hi (sub _ h)).mpr (up _ h),
    fun _ h p => (le h hi).mpr (least _ h (fun _ v => (le h (sub _ v)).mp (p _ v)))⟩

end IU1795.Forcing
end
