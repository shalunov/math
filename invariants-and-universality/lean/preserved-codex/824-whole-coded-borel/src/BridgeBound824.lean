import BridgePack824
import K8111Parameter
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU823FO IU821FO IU8111DC.Packed
namespace Brief824.Degree
universe u
variable {A : Sets.{u}} (h : ZF A)

theorem binary_correspondence :
    (∀ a : Real (modelOf h), real A (binary a) ∧
      (∀ i : N (modelOf h), A.app (binary a) i.v = (bit a i).v) ∧ streamReal (modelOf h) (binary a) = a) ∧
    (∀ x, real A x → binary (streamReal (modelOf h) x) = x) :=
  ⟨fun a => ⟨bit_graph_real h a,bit_graph_read h a,streamReal_graph h a⟩,
    fun _ x => graph_streamReal (M:=modelOf h) h x⟩

theorem bound_smallOpen {U : Real (modelOf h)} {j : N (modelOf h)} (b : IU821FO.Bound U j) :
    ∃ T, smallOpen A T j.v ∧ ∀ a : Real (modelOf h), openCover A T (binary a) ↔ OpenAt U j a :=
  move_open_bound h b

theorem donor_null {P : A.obj → Prop}
    (e : ∀ j : N (modelOf h), ∃ U : Real (modelOf h),
      IU821FO.Bound U j ∧ ∀ a : Real (modelOf h), P (binary a) → OpenAt U j a) :
    coinNull A P := by
  intro k nk
  obtain ⟨U,b,p⟩ := e ⟨k,nk⟩
  obtain ⟨T,t,a⟩ := bound_smallOpen h b
  refine ⟨T,t,?_⟩
  intro x rx px
  have y := (binary_correspondence h).2 x rx
  rw [← y] at px ⊢
  exact (a _).mpr (p _ px)

theorem donor_positive {P : A.obj → Prop} (u : positive A P) :
    ∃ j : N (modelOf h), ∀ U : Real (modelOf h),
      IU821FO.Bound U j → ∃ a : Real (modelOf h), P (binary a) ∧ ¬OpenAt U j a := by
  apply Classical.byContradiction
  intro r
  apply u
  apply donor_null h
  intro j
  apply Classical.byContradiction
  intro t
  apply r
  refine ⟨j,?_⟩
  intro U b
  apply Classical.byContradiction
  intro z
  exact t ⟨U,b,fun a p => Classical.byContradiction fun q => z ⟨a,p,q⟩⟩
end Brief824.Degree
