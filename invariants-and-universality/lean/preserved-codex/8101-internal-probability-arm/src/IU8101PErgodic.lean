import IU8101PInvariant
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R E K μ ν ξ ζ U : M.obj}

theorem localized_zero (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (k : ∀ i : N M, M.mem i.v K → RowErgodic M X Dm E μ i) (n : N M) :
    ZeroOneBlock M X Dm E K ν n := by
  have p := c.codes
  have o : M.sub M.omega M.omega := fun _ h => h
  have z : ZeroOneBlock M X Dm E K ν 0 := by
    intro V e l
    by_cases b : ∃ x, M.mem x V
    · obtain ⟨x,hx⟩ := b
      have eq := M.ext V (Part M X M.omega) fun y => ⟨e.1 _,fun y' =>
        (l x y (e.1 _ hx) y' (fun i u => (lt0 i u).elim)).mp hx⟩
      right
      rw [eq]
      exact m.1.one
    have eq := M.ext V M.empty fun x => iff_of_false (fun hx => b ⟨x,hx⟩) (M.empty_spec _)
    left
    rw [eq,m.1.empty]
  have step (i : N M) (ih : ZeroOneBlock M X Dm E K ν i) : ZeroOneBlock M X Dm E K ν (S i) := by
    intro V e l
    by_cases y : M.mem i.v K
    case neg => exact ih _ e (localized_earlier l y)
    have a := others_split i
    have h := product_law ad p s a.1
    have t := product_law ad p s (tail_sub a)
    let H := fun A => positiveHeads M X (others i) (single i) (arrayLaw M X Dm C μ (single i)) A
    have u {A : M.obj} (b : Event (piChart M X Dm M.omega) A) (g : Localized M X E K A (S i))
        (j : read M ν A ≠ M.empty) : read M ν (cylinder M X (others i) (H A)) = CutOne M := by
      have r := (section_law_graph p a t.1 b).2.1
      have q := (fubini_positive ad p s a m h t b).mp ((positive_iff _).mpr j)
      exact (ih _ (cylinder_event a.1 r) (localized_heads c t b g)).resolve_left
        (fun w => (positive_iff _).mp q ((cylinder_value p s a m h t r).symm.trans w))
    by_cases b : read M ν V = M.empty
    · exact .inl b
    right
    have w := u e l b
    have r := (section_law_graph p a t.1 e).2
    have d := diff_event (whole_event _ _ _) e
    have g := (section_law_graph p a t.1 d).2
    have sub : M.sub (cylinder M X (others i) (H (ClopenDiff M (Part M X M.omega) V)))
        (ClopenDiff M (Part M X M.omega) (cylinder M X (others i) (H V))) := by
      intro x
      unfold cylinder H
      rw [back_spec (rest_internal _ _),clopenDiff_spec,back_spec (rest_internal _ _),r.2,g.2]
      rintro ⟨hx,hz,q⟩
      refine ⟨hx,fun j => ?_⟩
      rcases invariant_single_zero ad c s m (k i y) h t e l hz with t'|t'
      · exact (positive_iff _).mp j.2.2 t'
      exact (positive_iff _).mp q t'
    have f := cylinder_event a.1 r.1
    have v := pi_null_sub p o m.1 (cylinder_event a.1 g.1) (diff_event (whole_event _ _ _) f)
      sub ((pi_full_iff p o m.1 f).mp w)
    apply (pi_full_iff p o m.1 e).mpr
    by_contra j
    exact zero_cut_ne_one M (v.symm.trans (u d (localized_diff l) j))
  exact D.ind (r:=ZeroOneBlock M X Dm E K ν) (zeroOneD _ _ _ _ _ (Num.norm (V.root M))) z step n

def BlockInvariant (M : Model.{u}) (X E K U : M.obj) :=
  ∀ x y, M.mem x (Part M X K) → M.mem y (Part M X K) →
    q M X E K x = q M X E K y → (M.mem x U ↔ M.mem y U)

theorem opposite (a : M.sub K M.omega) : Split M K (ClopenDiff M M.omega K) :=
  ⟨a,fun i => clopenDiff_spec _ _ i⟩

theorem finite_ergodic (ad : AD M) (c : CBER M X Dm C R E) (s : Supplied M X Dm μ)
    {n : N M} (b : M.sub K (initial M n.v))
    (k : ∀ i : N M, M.mem i.v K → RowErgodic M X Dm E μ i) (h : ProductLaw M X Dm μ K ξ)
    (e : Event (piChart M X Dm K) U) (r : BlockInvariant M X E K U) :
    read M ξ U = M.empty ∨ read M ξ U = CutOne M := by
  have p := c.codes
  have o : M.sub M.omega M.omega := fun _ t => t
  have a := opposite (K:=K) (fun _ z => prefix_sub n _ (b _ z))
  have l : Localized M X E K (cylinder M X K U) n := by
    intro x y hx hy g
    rw [cylinder,back_spec (rest_internal _ _),back_spec (rest_internal _ _),and_iff_right hx,and_iff_right hy]
    have u := rest_mem a.1 hx
    have v := rest_mem a.1 hy
    apply r _ _ u v
    apply (q_eq c.family a.1 u v).mpr
    intro j hj
    rw [(rest_spec _ _ _).2 _ hj,(rest_spec _ _ _).2 _ hj]
    let i : N M := ⟨j,a.1 _ hj⟩
    exact g i ((lt_prefix n i).mp (b _ hj)) hj
  have m := product_law ad p s o
  have y := localized_zero ad c s m k n _ (cylinder_event a.1 e) l
  rwa [cylinder_value p s a m h (product_law ad p s (tail_sub a)) e] at y

theorem saturation_conull (ad : AD M) (c : CBER M X Dm C R E) (s : Supplied M X Dm μ)
    {n : N M} (b : M.sub K (initial M n.v))
    (k : ∀ i : N M, M.mem i.v K → RowErgodic M X Dm E μ i) (h : ProductLaw M X Dm μ K ξ)
    (e : Event (piChart M X Dm K) U) (r : PositiveCut M (read M ξ U)) :
    ∃ W, Event (piChart M X Dm K) W ∧
      (∀ x, M.mem x (Part M X K) → (M.mem x W ↔
        ∃ y, M.mem y (Part M X K) ∧ q M X E K x = q M X E K y ∧ M.mem y U)) ∧
      read M ξ (ClopenDiff M (Part M X K) W) = M.empty := by
  have p := c.codes
  have a : M.sub K M.omega := fun _ t => prefix_sub n _ (b _ t)
  obtain ⟨W,y,o,v⟩ := finite_saturation ad c b ((bounded_chart p b _).mpr e.2)
  have w : Event (piChart M X Dm K) W := ⟨y,(bounded_chart p b _).mp o⟩
  have i : BlockInvariant M X E K W := by
    intro x z hx hz eq
    rw [v x hx,v z hz,eq]
  have d : M.sub U W := fun x t => (v x (e.1 _ t)).mpr ⟨x,e.1 _ t,rfl,t⟩
  have f := (finite_ergodic ad c s b k h w i).resolve_left
    (fun j => (positive_iff _).mp r (pi_null_sub p a h.1 e w d j))
  exact ⟨W,w,v,(pi_full_iff p a h.1 w).mp f⟩

end IU8101.FO.Probability
