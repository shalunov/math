import IU8101OneCoordinate

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace Category
variable {X Dm C R E W O U L x y z t : M.obj} {h n m : N M}
open ProductSpace

def Divided (M : Model.{u}) (X Dm C E : M.obj) (i : N M) (U : M.obj) :=
  let B := unitSpace X Dm C i
  (product M X Dm (one i)).Borel ((product M X Dm (one i)).test U) ∧
  B.Invariant E U ∧ ¬ B.Small (fun z => M.mem z U) ∧ ¬ B.Small (fun z => ¬ M.mem z U)

theorem dividedD (X Dm C E : M.obj) {i : Γ → N M} {U : Γ → M.obj} (n : Num A i) (v : V A U) :
    D A (fun z => Divided M X Dm C E (i z) (U z)) := by
  let B := full M X Dm C
  let a := oneV n
  exact (borelD X Dm (P:=fun z x => M.mem x (U z)) a ((V.last _).mem v.up.up.up)).and
    ((B.invariantD E a v).and
      (((B.smallBlockD (P:=fun z x => M.mem x (U z)) a ((V.last _).mem v.up.up)).neg).and
        (B.smallBlockD (P:=fun z x => ¬ M.mem x (U z)) a ((V.last _).mem v.up.up).neg).neg))

theorem Divided.trace {V₀ : M.obj} (u : Divided M X Dm C E n U)
    (e : ∀ x, M.mem x (Part M X (one n)) → (M.mem x U ↔ M.mem x V₀)) :
    Divided M X Dm C E n V₀ := by
  refine ⟨?_,?_,fun z => u.2.2.1 ((Small.congr (B:=unitSpace X Dm C n) e).mpr z),
    fun z => u.2.2.2 ((Small.congr (B:=unitSpace X Dm C n) (fun x hx => not_congr (e x hx))).mpr z)⟩
  · intro S σ
    obtain ⟨A₀,h,w⟩ := u.1 S σ
    exact ⟨A₀,h,fun x => (w x).trans (e _ x.property)⟩
  exact fun x y hx hy l => (e x hx).symm.trans ((u.2.1 _ _ hx hy l).trans (e y hy))

def dec (X Dm C : M.obj) (n : N M) (r : Real M) :=
  Chart.part M (Part M X (one n)) fun z =>
    let t := packed M Dm C (one n) z
    IU8111DC.eval (IU8111DC.tripleBasis M) r ((triple M).addr (play t,t))

theorem decV (X Dm C : M.obj) {i : Γ → N M} {r : Γ → Real M} (n : Num A i) (h : RV A r) :
    V A (fun a => dec X Dm C (i a) (r a)) := by
  unfold dec Chart.part
  apply V.pick (V.const _)
  apply D.all
  apply D.iff ((V.last _).mem (V.last _).up)
  apply D.and ((V.last _).mem (partV X (oneV n.up.up)))
  have d : RV A.up.up (fun t => packed M Dm C (one (i t.1.1)) t.2) :=
    packV (V.const _) (V.const _) (oneV n.up.up) (V.last _)
  exact IU8111DC.evalD _ h.up.up
    ((d.bit.graph.ord (V.const (graphOf (M:=M) (fun _ => 0)))).ord d.v)

theorem Divided.coded (u : Divided M X Dm C E n U) (ad : AD M) (p : Codes M X Dm C R) :
    ∃ r : Real M, Divided M X Dm C E n (dec X Dm C n r) := by
  have b := inverse_product (right_stream M) p (one_sub n) u.1
  obtain ⟨r,_,e⟩ := IU8101.ADSpecialization.IU8111DC.extract (IU8111DC.tripleBasis M) ad b.borel
  refine ⟨r,u.trace ?_⟩
  intro x hx
  let t := packed M Dm C (one n) x
  have w := e (play t,t)
  dsimp only at w
  erw [right_at (M:=M) (play t,t)] at w
  change ArrayTest M Dm C R (one n) (pack M Dm C (one n) x) ∧
    M.mem (unpack M X Dm C (one n) (pack M Dm C (one n) x)) U ↔ _ at w
  rw [unpack_pack p (one_omega n) hx,and_iff_right (packed_array p hx)] at w
  have d : RV (base M) (fun z => packed M Dm C (one n) z) := packedV _ _ _ (V.root M)
  have a := IU8111DC.evalD (IU8111DC.tripleBasis M) (RV.const r)
    ((d.bit.graph.ord (V.const (graphOf (M:=M) (fun _ => 0)))).ord d.v)
  exact w.trans ((Chart.part_spec a x).trans (and_iff_right hx)).symm
end Category
end IU8101.FO
