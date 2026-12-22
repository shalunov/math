module
public import OrdinaryPhysicalBanks16
public import ECCountCenterGuard16
@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Count.HP Return14 Phase15 Freeze15 Freeze15.Rows FlatSlice16 Tropical
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}
variable {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
variable {C:CoordinatesAt F b}{Γ:Set (WeightCone (n-B.h))}
namespace OrdinaryPath
variable (T:OrdinaryPath C Γ) {a:ℕ} {base:Set (Vec a)} {τ:Vec 3→CoordRing base→ₐ[ℂ]ℂ}
def ids (D:LiveBank base (n-B.h) τ (center C.v))(w:Fin (n-B.h)→ℚ)(δ:WeightCone (n-B.h)):Prop:=
  let f:=T.freeze D
  f.s=ratio (f.translateRecord w δ) f.pivot
/-- The actual, same-center Newton bank and the full inward normal patch
survive along a whole corrected tail. Extra finite Chow banks, including all
excluded fibres, use one common rational weight and real torus translation. -/
structure StableRecords (main:LiveBank base (n-B.h) τ (center C.v)) where
  P:Cell (Space (n-B.h))
  rat:rationalCell P
  sub:P.carrier⊆Γ
  projection:(interior (T.normMap '' P.carrier)).Nonempty
  whole:∀ᶠ t:ℝ in atTop,(Real.log t)⁻¹ • T.rho t∈P.carrier
  all:∀{J:Type} [Fintype J],∀D:J→LiveBank base (n-B.h) τ (center C.v),
    ∃w:Fin (n-B.h)→ℚ,(fun i=>(w i:ℝ))∈P.carrier ∧ ∃δ:Space (n-B.h),
      T.ids main w δ ∧ (∀j,T.ids (D j) w δ) ∧ ∃U:Set (Space (finrank ℝ C.read.ker)),IsOpen U ∧ U.Nonempty ∧
      U⊆T.normMap '' {u|u∈P.S ∧ ∀j,P.active (fun i=>(w i:ℝ)) j → P.a j u≤0}
theorem common_records (main:LiveBank base (n-B.h) τ (center C.v))
    (inj:Function.Injective main.data.w)(Y:Set (Vec (a+(n-B.h))))(valid:∀ω:CoordRing base→ₐ[ℂ]ℂ,ω main.h≠0→main.data.valid Y ω)
    (same:Γ=valuedSupport main.data.w (T.freeze main).residue (fun i=>(main.order i:ℝ))):Nonempty (T.StableRecords main):=by
  classical
  let Z:=T.freeze main
  have inj':Function.Injective Z.data.w:=inj
  obtain ⟨K,eq⟩:=Z.valued_polyhedra inj' Y valid T.near T.clock
  obtain ⟨P,rat,sub,op,tail⟩:=stable_score_face Z.data.w Z.residue (fun i=>(Z.order i:ℚ)) K (same.trans eq) T.normMap T.realC T.real_tame T.visible_real
  refine ⟨⟨P,rat,sub,op,?_,?_⟩⟩
  · filter_upwards [tail,T.rho_eq] with t h eq; rwa [←eq]
  intro J inst D
  let banks:=fun j:Option J=>T.freeze (j.elim main D)
  obtain ⟨w,hit,δ,prof⟩:=initial_weights P rat _ tail T.shift T.shift_real banks T.near T.clock
  have all(j:Option J):T.ids (j.elim main D) w δ:=
    (banks j).translate_normalize T.near T.clock w δ (fun i _=>.of_forall (T.shift_im ((banks j).diff i)))
      (fun i nz s=>(prof j i nz).1 s) (fun i nz l=>(prof j i nz).2 l)
  exact ⟨w,hit,δ,all none,fun j=>all (some j),projected_inward_patch P T.normMap op hit⟩
end OrdinaryPath
end EAC.ResultI.StrictCone.OrdLift16
end
