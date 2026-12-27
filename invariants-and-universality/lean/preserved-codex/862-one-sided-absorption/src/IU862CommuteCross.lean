import IU862CommuteOuter

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4300000
set_option maxRecDepth 6200

/-- Insert two prescribed rows, keeping a common constant tail. -/
def FrontPair (M : Model.{u}) (a b t : M.obj) :=
  InternalGraph M M.omega (fun i =>
    if i = (0 : N M).v then a else if i = (1 : N M).v then b else t)

theorem front_graph (a b t : M.obj) : GraphOn M M.omega (FrontPair M a b t)
    (fun i => if i = (0 : N M).v then a else if i = (1 : N M).v then b else t) :=
  internal_graph_spec (V.ite ((V.root M).eq (V.const _)) (V.const a)
    (V.ite ((V.root M).eq (V.const _)) (V.const b) (V.const t)))

theorem front_maps {a b t X : M.obj} (ha : M.mem a X) (hb : M.mem b X) (ht : M.mem t X) :
    Maps M M.omega X (FrontPair M a b t) := by
  apply maps_of_graph (front_graph _ _ _)
  intro i _
  split
  · exact ha
  · split <;> assumption

theorem front_zero (a b t : M.obj) :
    read M (FrontPair M a b t) (0 : N M).v = a := by
  rw [at_read (front_graph _ _ _) (0 : N M).ok,ite_eq_left rfl]

theorem front_one (a b t : M.obj) :
    read M (FrontPair M a b t) (1 : N M).v = b := by
  have lt : (1 : N M).v ≠ (0 : N M).v := fun e => sn 0 (N.ext e)
  rw [at_read (front_graph _ _ _) (1 : N M).ok,ite_eq_right lt,ite_eq_left rfl]

theorem front_swapped (a b t : M.obj) :
    Swapped M (FrontPair M b a t) (FrontPair M a b t) := by
  refine ⟨by rw [front_zero,front_one],by rw [front_one,front_zero],fun i h => ?_⟩
  have ne : i.v ≠ (1 : N M).v := fun e => ne_of_lt h (N.ext e).symm
  have nz : i.v ≠ (0 : N M).v := fun e => ne_of_lt (llt (zle _) h) (N.ext e).symm
  rw [at_read (front_graph _ _ _) i.ok,at_read (front_graph _ _ _) i.ok,
    ite_eq_right nz,ite_eq_right ne,ite_eq_right nz,ite_eq_right ne]

theorem front_rows {μ ν ρ U V W : M.obj}
    (au : BorelProbability M μ ∧ Ultra M (Deg M) U ∧ RowRepresentsDegreeLaw M μ U)
    (bv : BorelProbability M ν ∧ Ultra M (Deg M) V ∧ RowRepresentsDegreeLaw M ν V)
    (tw : BorelProbability M ρ ∧ Ultra M (Deg M) W ∧ RowRepresentsDegreeLaw M ρ W) :
    GenuineRepresentingRows M (FrontPair M μ ν ρ) (FrontPair M U V W) := by
  have wr {Y : M.obj} (u : Ultra M (Deg M) Y) : M.mem Y (M.power (M.power (Deg M))) :=
    (M.power_spec _ _).mpr (fun _ h => (M.power_spec _ _).mpr (u.sub h))
  refine ⟨front_maps ((mapSpace_spec _ _ _).mpr au.1.1)
    ((mapSpace_spec _ _ _).mpr bv.1.1) ((mapSpace_spec _ _ _).mpr tw.1.1),
    front_maps (wr au.2.1) (wr bv.2.1) (wr tw.2.1),fun i => ?_⟩
  rw [at_read (front_graph _ _ _) i.ok,at_read (front_graph _ _ _) i.ok]
  split
  · exact au
  · split
    · exact bv
    · exact tw

theorem first_two_test {laws W : M.obj} (ad : AD M)
    (r : GenuineRepresentingRows M laws W) (P : M.obj → M.obj → Prop)
    (d : ∀ {Γ : Type u} {A : Ctx M Γ} {a b : Γ → M.obj}, V A a → V A b →
      D A (fun z => P (a z) (b z))) :
    (Big M (ActualDegreeFull M laws) fun x =>
      P (read M x (0 : N M).v) (read M x (1 : N M).v)) ↔
    (Big M (read M W (0 : N M).v) fun a => Big M (read M W (1 : N M).v) (P a)) := by
  obtain ⟨Q,f,_,u,init,_⟩ := printed_determination_by_finite_marginals_8_6_1 ad r
  let T := fun x => P (read M x (0 : N M).v) (read M x (1 : N M).v)
  have dt : D (base M) T := d ((V.root M).rd (V.const _)) ((V.root M).rd (V.const _))
  have q := f.2.2.1
  have w := f.2.2.2.1
  have step := f.2.2.2.2.1
  have g := prefixRestriction_map (nat_sub_omega (S (1 : N M)))
  refine Iff.trans ?_ ((big_pull u (q _) g.1 (init _) dt).symm.trans ?_)
  · apply big_congr u
    intro x hx
    unfold T
    rw [g.2 _ hx,at_read (restrict_graph _ _) (ltS.mpr (zle 1)),
      at_read (restrict_graph _ _) (next 1)]
  refine (extended_test (q 1) (w 1) (q _) (step 1) dt).trans ?_
  have de : D (base M) (fun x => Big M (read M W (1 : N M).v)
      (P (read M x (0 : N M).v))) :=
    dBig _ (d ((V.root M).up.rd (V.const _)) (V.last _))
  refine Iff.trans ?_ ((extended_test (q 0) (w 0) (q _) (step 0) de).trans ?_)
  · apply big_congr (q 1)
    intro x _
    apply big_congr (w 1)
    intro y _
    unfold T
    rw [readAppendLast,readAppendOld (show (0 : N M) < 1 from next 0)]
  · rw [bigDiracZero (q 0)]
    simp only [readAppendLast]

theorem readTapeDegree (x : Real M) (i : N M) :
    read M (TapeDegrees M x) i.v = degree (IU881.row M x i) := by
  rw [TapeDegrees,degreeGraph_read _ i.ok,unflatten_read_at,view_eq]

theorem swapped_front_cross {laws W laws' W' : M.obj} (ad : AD M)
    (r : GenuineRepresentingRows M laws W) (r' : GenuineRepresentingRows M laws' W')
    (c : SwapClopenMass M laws laws')
    (e₀ : read M W' (0 : N M).v = read M W (1 : N M).v)
    (e₁ : read M W' (1 : N M).v = read M W (0 : N M).v) :
    Cross M (read M W (0 : N M).v) (read M W (1 : N M).v) := by
  intro H
  have l := first_two_test ad r (M.atPair H) (fun x y => (x.ord y).mem (V.const H))
  have k := first_two_test ad r' (fun x y => M.atPair H y x)
    (fun x y => (y.ord x).mem (V.const H))
  rw [e₀,e₁] at k
  refine l.symm.trans (Iff.trans ?_ k)
  let X := Arrays M M.omega
  let a := (V.root M).rd (V.const (0 : N M).v)
  let b := (V.root M).rd (V.const (1 : N M).v)
  obtain ⟨E,e⟩ := sep X ((a.ord b).mem (V.const H))
  obtain ⟨F,f⟩ := sep X ((b.ord a).mem (V.const H))
  have se : M.sub E X := fun z h => ((e z).mp h).1
  have sf : M.sub F X := fun z h => ((f z).mp h).1
  have eq : ProductPush M laws E = ProductPush M laws' F := by
    apply swap_outer (genuine_rows_projective r) (genuine_rows_projective r') c
      (degreePullback_sub _) (degreePullback_sub _)
    intro x
    rw [degreePullback_real,degreePullback_real,e,f,
      and_iff_right (tapeDegrees_arrays _),and_iff_right (tapeDegrees_arrays _),
      readTapeDegree,readTapeDegree,readTapeDegree,readTapeDegree,swap_head,swap_second]
  obtain ⟨_,_,_,u,_,_⟩ := printed_determination_by_finite_marginals_8_6_1 ad r
  obtain ⟨_,_,_,v,_,_⟩ := printed_determination_by_finite_marginals_8_6_1 ad r'
  refine Iff.trans ?_ ((u.big_iff se).trans (Iff.trans ?_ ((v.big_iff sf).symm.trans ?_)))
  · exact big_congr u fun x hx => by rw [e,and_iff_right hx]; rfl
  · rw [actualDegreeFull_spec,actualDegreeFull_spec,and_iff_right se,and_iff_right sf,eq]
  · exact big_congr v fun x hx => by rw [f,and_iff_right hx]; rfl

theorem represented_cross_of_swap {μ ν U V : M.obj} (ad : AD M)
    (au : BorelProbability M μ ∧ Ultra M (Deg M) U ∧ RowRepresentsDegreeLaw M μ U)
    (bv : BorelProbability M ν ∧ Ultra M (Deg M) V ∧ RowRepresentsDegreeLaw M ν V)
    (c : SwapClopenMass M (FrontPair M μ ν μ) (FrontPair M ν μ μ)) :
    Cross M U V := by
  have h := swapped_front_cross ad (front_rows au bv au) (front_rows bv au au)
    c (by rw [front_zero,front_one]) (by rw [front_one,front_zero])
  rwa [front_zero,front_one] at h

theorem represented_commutes_of_swap {laws W : M.obj} (ad : AD M)
    (r : GenuineRepresentingRows M laws W)
    (c : ∀ i j : N M, let μ := read M laws i.v; let ν := read M laws j.v
      SwapClopenMass M (FrontPair M μ ν μ) (FrontPair M ν μ μ)) :
    Commutes M (ActualDegreeFull M laws) :=
  represented_commutes_of_pairwise ad r (fun i j =>
    represented_cross_of_swap ad (r.2.2 i) (r.2.2 j) (c i j))

end IU862.Native.Arithmetic
end
