import J821Language
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

theorem borelD (a : V A f) (b : RV A x) : D A (fun t => Borel (f t) (x t)) := by
  unfold Borel
  apply D.and
  · apply D.all
    apply D.iff ((V.last _).mem a.up)
    apply D.exR; apply D.exR
    let c := RV.view (V.last A.up)
    let d := RV.view (V.last A.up.up)
    exact ((V.last A).up.up.eq (c.up.v.ord d.v)).and (readsD b.up.up.up c.up d)
  · jl

theorem typedD (a : V A f) : D A (fun t => Typed M (f t)) := by unfold Typed; jl
theorem totalD (a : V A f) : D A (fun t => Total M (f t)) := by unfold Total; jl
theorem measureD (a : V A f) : D A (fun t => MeasurePart M (f t)) := by
  unfold MeasurePart
  repeat' first | with_reducible apply borelD | with_reducible apply smallD | jl1
theorem categoryD (a : V A f) : D A (fun t => CategoryPart M (f t)) := by
  unfold CategoryPart
  repeat' first | with_reducible apply borelD | with_reducible apply denseD | jl1

def Instance821 (M : Model.{u}) (R : M.obj) :=
  Typed M R → Total M R → Selection M R

theorem instanceD (a : V A f) : D A (fun t => Instance821 M (f t)) :=
  (typedD a).imp ((totalD a).imp ((measureD a).and (categoryD a)))

/-- A single formula with parameters, before any use of AD. The free
relation variable runs over the entire domain of the structure. -/
theorem instance_formula (M : Model.{u}) :
    ∃ s : Nat → M.obj, ∃ φ : Formula, ∀ R,
      φ.holds M.mem (push R s) ↔ Instance821 M R := by
  obtain ⟨l,h,d⟩ := instanceD (V.root M)
  obtain ⟨s,e⟩ := extract l h
  exact ⟨s,d id (fun i x => push x s i) e⟩

theorem bit_one {a : Real M} {i : N M} : bit a i = 1 ↔ M.mem i.v a.v := by
  unfold bit
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false (Ne.symm nz) ‹_›

theorem mark_set (P : N M → N M → Prop)
    (d : D (base M) (fun t => P (lo (asN M t)) (hi (asN M t)))) :
    ∃ B : Real M, ∀ i w, Mark B i w ↔ P i w := by
  obtain ⟨b,h⟩ := sep M.omega d
  refine ⟨⟨b,fun z hz => ((h z).mp hz).1⟩,fun i w => ?_⟩
  change M.mem (cp i w).v b ↔ _
  rw [h,asN_v,lo_cp,hi_cp,and_iff_right (cp i w).ok]

theorem reads_unique {C a b d : Real M} (h : Reads C a b) (k : Reads C a d) : b = d :=
  Real.by_mem fun _ => bit_one.symm.trans (((h _).trans (k _).symm).trans bit_one)

theorem reads_total (C a : Real M) : ∃ b, Reads C a b := by
  let P := fun i => ∃ j, ∀ k, OpenAt C (cp i (cp j k)) a
  have d : D (base M) (fun t => P (asN M t)) := by unfold P; jl
  obtain ⟨b,r⟩ := sep M.omega d
  refine ⟨⟨b,fun z hz => ((r z).mp hz).1⟩,fun i => ?_⟩
  rw [bit_one]
  change M.mem i.v b ↔ P i
  rw [r,asN_v,and_iff_right i.ok]

theorem pair_bound {x y A : M.obj} (hx : M.mem x A) (hy : M.mem y A) :
    M.mem (M.ordered x y) (M.power (M.power A)) := by
  apply (M.power_spec _ _).mpr
  intro z hz
  rcases (M.pair_spec _ _ _).mp hz with rfl|rfl <;>
    apply (M.power_spec _ _).mpr <;> intro w hw <;>
    rcases (M.pair_spec _ _ _).mp hw with rfl|rfl <;> assumption

theorem read_rel {G : M.obj} {C : Real M}
    (d : ∀ z, M.mem z G ↔ ∃ a b : Real M, z = M.ordered a.v b.v ∧ Reads C a b)
    {a b : Real M} : Rel G a b ↔ Reads C a b := by
  rw [Rel,d]
  constructor
  · rintro ⟨u,v,e,r⟩
    obtain ⟨h,k⟩ := op_inj (M:=M) e
    rwa [Real.ext h,Real.ext k]
  · exact fun r => ⟨_,_,rfl,r⟩

theorem graph_of_code (C : Real M) : ∃ G : M.obj, Borel G C := by
  let X := M.power M.omega
  let P := fun z => ∃ a b : Real M, z = M.ordered a.v b.v ∧ Reads C a b
  have d : D (base M) P := by
    unfold P
    repeat' first | with_reducible apply readsD | jl1
  obtain ⟨G,e⟩ := sep (M.power (M.power X)) d
  have m : ∀ z, M.mem z G ↔ P z := by
    intro z
    rw [e]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨a,b,rfl,_⟩ := h
    exact pair_bound ((M.power_spec _ _).mpr a.sub) ((M.power_spec _ _).mpr b.sub)
  refine ⟨G,m,fun a => ?_,fun _ _ _ r t =>
    congrArg Real.v (reads_unique ((read_rel m).mp r) ((read_rel m).mp t))⟩
  obtain ⟨b,h⟩ := reads_total C a
  exact ⟨b,(read_rel m).mpr h⟩

end IU821FO

