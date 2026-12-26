import IU622TupleChart
open IU16410 IU823FO Classical IU622F
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622Join
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

open IU311Internal
variable {m : N M} {R p C : M.obj}

/-- Restrict an arbitrary set of pairs to its actual finite-product chart. -/
def exceptionSet (M : Model.{u}) (m : N M) (R : M.obj) :=
  IU311Internal.cut M (Boards M (S m).v)
    (fun p => M.atPair R (former M m p) (graphAt M p m.v))

theorem vExceptionSet (m : N M) (hf : V A f) :
    V A (fun t => exceptionSet M m (f t)) := by
  unfold exceptionSet Sets.atPair
  apply vCut (V.const _)
  exact (V.ord (vFormer m (V.last _)) (vGraphAt (V.last _) (V.const _))).mem hf.up

theorem mem_exception (hp : IU311Internal.Fits M (S m).v M.empty p) (R : M.obj) :
    M.mem p (exceptionSet M m R) ↔ M.atPair R (former M m p) (graphAt M p m.v) := by
  have d : D (base M) (fun p => M.atPair R (former M m p) (graphAt M p m.v)) :=
    (V.ord (vFormer m (V.root M)) (vGraphAt (V.root M) (V.const _))).mem (V.const _)
  unfold exceptionSet
  rw [mem_cut _ d,and_iff_right ((mem_boards _ _).mpr hp.1)]

theorem small_iff_residual (hc : CantorDomain M C) (m : N M) (R : M.obj) :
    SmallSet M C m R ↔ Residual M (S m).v M.empty (fun p => ¬M.mem p (exceptionSet M m R)) := by
  constructor
  · rintro ⟨a,d,u⟩
    apply (residual_of_dense d).mono
    intro p hp all h
    obtain ⟨j,k⟩ := u _ _ (former_map hc m p) ((hc _).mpr (cantor_ok _))
      ((mem_exception hp R).mp h)
    obtain ⟨w,s,b⟩ := all j
    exact k w s ((box_rect hp w).mp b)
  · rintro ⟨G,t,s⟩
    obtain ⟨a,d,h⟩ := dense_of_tests t
    refine ⟨a,d,?_⟩
    intro x y hx hy e
    obtain ⟨p,hp,rfl,rfl⟩ := tuple_board hc hx hy
    apply Classical.byContradiction
    intro no
    apply s p hp _ ((mem_exception hp R).mpr e)
    apply h p hp
    intro j
    apply Classical.byContradiction
    intro k
    exact no ⟨j,fun w g b => k ⟨w,g,(box_rect hp w).mpr b⟩⟩

/-- The model's ordinary AD suffices for all charts and all internal
well-orders. The union here is the membership union of the actual range. -/
theorem ordered_unions (ad : AD M) (hc : CantorDomain M C) : OrderedUnions M C := by
  intro m B W I F R wo _ ran rows
  have v : V (base M) (fun i => exceptionSet M m (read M F i)) :=
    vExceptionSet m ((V.const F).rd (V.root M))
  have all := indexed_boards ad wo (S m) _ v
    (fun i hi => (small_iff_residual hc m _).mp (rows i hi))
  apply (small_iff_residual hc m _).mpr
  apply all.mono
  intro p hp safe h
  obtain ⟨U,hu,e⟩ := (M.union_spec _ _).mp ((mem_exception hp _).mp h)
  obtain ⟨i,hi,rfl⟩ := (ran U).mp hu
  exact safe i hi ((mem_exception hp _).mpr e)

theorem ordinary_omission {mode : IU622.Mode} (L : IU622.Data (native M) mode) (ad : AD M) :
    ∃ P K S' T, Perfect M L.C P ∧ Perfect M L.C K ∧ Omission L P K S' T := by
  obtain ⟨P,K,A,B,h⟩ := common_omission L ad (ordered_unions ad L.cantor)
  exact ⟨P,K,A,B,copy_perfect L.cantor h.1,copy_perfect L.cantor h.2.1,h⟩

/-- The simultaneous omission conclusion under ordinary internal AD.
The input families may have different ordinal lengths. -/
theorem ordinary_joint (H : IU622.Data (native M) .hc)
    (L : IU622.Data (native M) .tagged) (rows : L.κ = H.κ) (rels : L.E = H.E)
    (ad : AD M) :
    ∃ P K S' T, Perfect M H.C P ∧ Perfect M H.C K ∧
      Omission H P K S' T ∧ Omission L P K S' T :=
  same_restrictions H L rows rels ad (ordered_unions ad H.cantor)

end IU622Join
