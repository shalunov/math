import IU11121Model
set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {δ p q n : V.obj}

/-- Finite initial-segment functions ω → δ form the standard dense
presentation of the collapse. Validity is internal, including length. -/
def LevyGraph (V : ZFCModel.{0}) (p n δ : V.obj) : Prop :=
  (∀ t, V.mem t p → ∃ i j, V.mem i n ∧ V.mem j δ ∧ t = V.ordered i j) ∧
  ∀ i, V.mem i n → ∃ j, V.mem j δ ∧ V.atPair p i j ∧
    ∀ k, V.atPair p i k → k = j

theorem LevyGraph.map (h : LevyGraph V p n δ) : V.Map p n δ :=
  (Rel.map (P := V.atPair p) ⟨h.1,fun _ _ _ _ => Iff.rfl⟩ (fun i hi => by
    obtain ⟨j,hj,z,u⟩ := h.2 _ hi
    exact ⟨j,hj,z,fun z _ hz => u z hz⟩)).1

theorem LevyGraph.of_map (h : V.Map p n δ) : LevyGraph V p n δ := by
  constructor
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := h.1 _ ht
    exact ⟨_,_,hi,(h.2 _ hi).1,rfl⟩
  · intro i hi
    exact ⟨_,(h.2 _ hi).1,(h.2 _ hi).2,fun k r => (map_at h r).symm⟩

def LevyCondition (V : ZFCModel.{0}) (δ p : V.obj) : Prop :=
  ∃ n, V.mem n V.omega ∧ LevyGraph V p n δ

def levyOrder (V : ZFCModel.{0}) (δ : V.obj) : Order V.toSets where
  valid := LevyCondition V δ
  below := fun p q => V.sub q p
  refl := fun _ _ _ h => h
  trans := fun _ _ _ r s _ h => r _ (s _ h)

theorem levy_empty (V : ZFCModel.{0}) (δ : V.obj) : (levyOrder V δ).valid V.empty := by
  refine ⟨V.empty,V.laws.infinity.1.1,?_⟩
  exact ⟨fun _ h => (V.laws.empty_spec _ h).elim, fun _ h => (V.laws.empty_spec _ h).elim⟩

theorem levy_carrier (V : ZFCModel.{0}) (δ : V.obj) :
    ∃ C, ∀ p, V.mem p C ↔ LevyCondition V δ p := by
  obtain ⟨Q,hQ⟩ := V.cartesian V.omega δ
  obtain ⟨C,hC⟩ := V.cut (V.power Q) (push V.omega (V.env δ))
    (fun s => ∃ n, V.mem n (s 1) ∧ LevyGraph V (s 0) n (s 2)) (by
      unfold LevyGraph
      sets16410)
  change ∀ p, V.mem p C ↔ V.mem p (V.power Q) ∧ LevyCondition V δ p at hC
  refine ⟨C,fun p => (hC p).trans ⟨And.right,?_⟩⟩
  rintro ⟨n,hn,m⟩
  refine ⟨(V.laws.power_spec _ _).mpr ?_,n,hn,m⟩
  intro t ht
  obtain ⟨i,j,hi,hj,rfl⟩ := m.1 _ ht
  exact (hQ _).mpr ⟨i,j,V.omega_ord.1 _ hn _ hi,hj,rfl⟩

noncomputable def levyPresentation (V : ZFCModel.{0}) (δ : V.obj) :
    Presentation (levyOrder V δ) := by
  classical
  let C := (levy_carrier V δ).choose
  have hC := (levy_carrier V δ).choose_spec
  apply Classical.choice
  obtain ⟨R,hR⟩ := V.relate C C (V.env V.empty) (fun s => V.sub (s 1) (s 0))
    (by apply ZFCModel.D.sub)
  refine ⟨⟨C,R,hC,?_⟩⟩
  intro p q
  constructor
  · intro e
    obtain ⟨i,j,hi,hj,t⟩ := hR.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj t
    exact ⟨(hC _).mp hi,(hC _).mp hj,(hR.2 _ _ hi hj).mp e⟩
  · rintro ⟨h,k,r⟩
    exact (hR.2 _ _ ((hC _).mpr h) ((hC _).mpr k)).mpr r

end IU13B2.Dyadic.InternalTree.Loom
