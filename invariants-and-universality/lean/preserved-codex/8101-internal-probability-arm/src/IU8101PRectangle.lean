import IU8101PMaps
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {μ L : M.obj}

theorem Rows.shift (s : Rows M L) (k : N M) : Rows M (ShiftLawBank M L k) := by
  refine ⟨(shifted_row_probabilities s.coded k).row_maps.1,fun i => ?_⟩
  rw [shiftLawBank_read]
  exact s.2 _

theorem Rows.law (s : Rows M L) (ad : AD M) : BorelProbability M (joint M L) :=
  (actual_borel_product_probability ad s.coded).1

theorem plain_split (m : BorelProbability M μ) (n : N M) (x : Real M) :
    read M μ (TapeCylinder M n x) =
      CutAdd M (read M μ (TapeCylinder M (S n) (ChildTape M x n 0)))
        (read M μ (TapeCylinder M (S n) (ChildTape M x n 1))) :=
  child_sum m (P:=id) id (fun _ => True) (fun _ _ _ => (and_iff_right trivial).symm)
    native_borel_cylinder n x

theorem tile_split (m : BorelProbability M μ) {T : M.obj} (t : Native M T) (n : N M) (x : Real M) :
    read M μ (tile M (TapeCylinder M n x) T) =
      CutAdd M (read M μ (tile M (TapeCylinder M (S n) (ChildTape M x n 0)) T))
        (read M μ (tile M (TapeCylinder M (S n) (ChildTape M x n 1)) T)) :=
  child_sum m (P:=fun U => tile M U T) (lead M) (fun z =>
    M.mem z (back M (IU882.C M) (dropRow M) T)) (fun _ _ _ => back_spec (lead_stream M).defn _ _ _)
    (fun _ _ => tile_native (native_borel_cylinder _ _) t) n x

theorem tile_coarsen {ν c T : M.obj} (m : BorelProbability M μ) (r : BorelProbability M ν)
    (t : Native M T) (a : M.mem c (NumberCuts M)) (h : N M)
    (q : ∀ x : Real M, read M μ (tile M (TapeCylinder M h x) T) =
      CutMul M c (read M ν (TapeCylinder M h x))) (n : N M) (l : n ≤ h) (x : Real M) :
    read M μ (tile M (TapeCylinder M n x) T) = CutMul M c (read M ν (TapeCylinder M n x)) := by
  let P := fun j : N M => ∀ i : N M, i ≤ h → h ≤ plus i j → ∀ y : Real M,
    read M μ (tile M (TapeCylinder M i y) T) = CutMul M c (read M ν (TapeCylinder M i y))
  have d : D (base M) (fun z => P (asN M z)) := by
    unfold P
    apply D.allN
    have i := Num.norm (V.last (base M))
    apply D.imp (i.le (Num.const _))
    apply D.imp ((Num.const _).le (i.add (Num.norm (V.root M)).up))
    apply D.allR
    have w := rvTapeCylinder i.up (RV.view (V.last (base M).up))
    exact ((V.const μ).rd (backV (lead_stream M).defn _ w)).eq
      (vCutOp true (V.const c) ((V.const ν).rd w))
  have z : P 0 := by
    intro i b e
    rw [p0] at e
    rw [anti b e]
    exact q
  have s (j : N M) (ih : P j) : P (S j) := by
    intro i b e y
    rcases b with rfl|b
    · exact q y
    have u : h ≤ plus (S i) j := by rwa [sp,←ps]
    rw [tile_split m t,plain_split r,ih _ (Sle.mpr b) u,ih _ (Sle.mpr b) u,
      cut_left_distrib a (r.1.2 _ (native_borel_cylinder _ _)) (r.1.2 _ (native_borel_cylinder _ _))]
  exact D.ind (r:=P) d z s h n l (leQ _ _) x

theorem cylinder_tile (ad : AD M) (s : Rows M L) (n k : N M) (x y : Real M) :
    read M (joint M L) (tile M (TapeCylinder M n x) (TapeCylinder M k y)) =
      CutMul M (read M (joint M (ShiftLawBank M L 1)) (TapeCylinder M k y))
        (read M (read M L (0 : N M).v) (TapeCylinder M n x)) := by
  obtain ⟨j,h,t⟩ := headTail_succ_depth_widen n k
  have v := native_borel_cylinder k y
  have b := (s.shift 1).law ad
  apply tile_coarsen (s.law ad) (s.2 0) v (b.1.2 _ v) _ _ _ h x
  intro r
  have loc : TapeLocal M (TapeCylinder M k y) (TailDepth (S j)) := by
    intro p q g
    rw [tapeCylinder_spec,tapeCylinder_spec,view_eq,view_eq,
      and_iff_right ((IU882.C_spec _).mpr ⟨p,rfl⟩),and_iff_right ((IU882.C_spec _).mpr ⟨q,rfl⟩)]
    exact ⟨fun e i l => (e i l).trans (g i (tll l t)),fun e i l => (e i l).trans (g i (tll l t)).symm⟩
  rw [physical_tile,cutMul_comm (b.1.2 _ v) ((s.2 0).1.2 _ (native_borel_cylinder _ _))]
  exact measured_clopen_physical_rectangle s.coded ad (s.2 0) j r (native_event v) loc

theorem tile_formula (ad : AD M) (s : Rows M L) {U T : M.obj} (u : Native M U) (t : Native M T) :
    read M (joint M L) (tile M U T) =
      CutMul M (read M (read M L (0 : N M).v) U) (read M (joint M (ShiftLawBank M L 1)) T) := by
  have h := s.2 0
  have b := (s.shift 1).law ad
  rw [tile_flip]
  apply scaled_extension (s.law ad) b (h.1.2 _ u) (probability_cut_bounded h u)
    (drop_stream M).defn (fun _ => stream_back (drop_stream M)
      (stream_back (lead_stream M) (actualBorel_sigma M).2.1 u)) _ T t
  intro k y
  have v := native_borel_cylinder k y
  rw [←tile_flip,cutMul_comm (h.1.2 _ u) (b.1.2 _ v)]
  exact scaled_extension (s.law ad) h (b.1.2 _ v) (probability_cut_bounded b v)
    (lead_stream M).defn (fun _ => stream_back (lead_stream M)
      (stream_back (drop_stream M) (actualBorel_sigma M).2.1 v))
    (fun n x => cylinder_tile ad s n k x y) U u

end IU8101.FO.Probability
