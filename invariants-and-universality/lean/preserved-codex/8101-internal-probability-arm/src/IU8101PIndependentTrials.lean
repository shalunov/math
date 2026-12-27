import IU8101PWindows
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R μ ν E Z U : M.obj}

theorem separate_row (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (m : ProductLaw M X Dm μ M.omega ν) (z : Trials M X Dm E μ Z)
    (n i : N M) (h : n ≤ i) :
    read M ν (window M X Z M.omega n (S i)) =
      CutMul M (read M ν (window M X Z M.omega n i)) (read M (read M μ i.v) (read M Z i.v)) := by
  have a := others_split i
  have b := product_law ad p s a.1
  have t := product_law ad p s (tail_sub a)
  have r (k : N M) (y : k < i) : M.mem k.v (others i) :=
    (others_spec _ _).mpr ⟨k.ok,fun e => ir i (by rwa [N.ext e] at y)⟩
  have w := window_event p z n i r
  let W := window M X Z (others i) n i
  have eq : cylinder M X (others i) W = window M X Z M.omega n i := by
    apply M.ext
    intro x
    unfold W
    rw [cylinder,back_spec (rest_internal _ _),window_spec,window_spec]
    apply and_congr_right
    intro hx
    rw [and_iff_right (rest_mem a.1 hx)]
    apply forall_congr'
    intro k
    apply imp_congr_right
    intro y
    rw [(rest_spec _ _ _).2 _ (r _ y)]
  let T := back M (Part M X (single i)) (fun x => read M x i.v) (read M Z i.v)
  have d : Internal M (fun x => read M x i.v) := fun v => v.rd (V.const _)
  have g := (single_spec i i.v).mpr rfl
  have y : Event (piChart M X Dm (single i)) T := by
    refine ⟨fun _ x => ((back_spec (f:=fun x => read M x i.v) d _ (read M Z i.v) _).mp x).1,fun S σ => ?_⟩
    obtain ⟨H,u,l⟩ := (coordinate p i g).preimage (z.2 i).1.2 S σ
    exact ⟨H,u,fun x => (l x).trans ((back_spec (f:=fun x => read M x i.v) d _ (read M Z i.v) x.val).trans (and_iff_right x.property)).symm⟩
  have e : cylinder M X (single i) T = coordEvent M X i (read M Z i.v) := by
    apply M.ext
    intro x
    unfold T
    rw [cylinder,back_spec (rest_internal _ _),back_spec (f:=fun x => read M x i.v) d,coord_spec,(rest_spec _ _ _).2 _ g]
    exact and_congr_right fun hx => and_iff_right (rest_mem (tail_sub a) hx)
  have q : cross M X (others i) (single i) W T = window M X Z M.omega n (S i) := by
    rw [cross,eq,e]
    apply M.ext
    intro x
    rw [tapeMeet_spec,window_spec,coord_spec,window_spec]
    refine ⟨fun j => ⟨j.1.1,?_⟩,fun j => ⟨⟨j.1,fun k l => j.2 k (ltS.mpr (.inr l))⟩,j.1,j.2 i (next i) h⟩⟩
    intro k u v
    rcases ltS.mp u with rfl|f
    · exact j.2.2
    exact j.1.2 k f v
  rw [←q,independent p s a m b t w y,←cylinder_value p s a m b t w,eq,
    ←cylinder_value p s (single_split i) m t b y,e,coordinate_value ad p s m i (z.2 i).1]

theorem double_bound (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (z : Trials M X Dm E μ Z) (i : N M) (b : ¬ RowErgodic M X Dm E μ i) :
    let A := read M (read M μ i.v) (read M Z i.v)
    M.sub (CutAdd M A A) (CutOne M) := by
  have u := (z.2 i).1
  have d := row_top (read M X i.v) (read M Dm i.v)
  have k := (s.2 i).cuts _ u
  have f := diff_event d u
  have r := row_split (p.atCoord i) (s.2 i) u d
  have q (W : M.obj) (e : Event (space M (read M X i.v) (read M Dm i.v)) W) :
      TapeMeet M (read M X i.v) W = W := M.ext _ _ fun x =>
    (tapeMeet_spec _ _ _).trans ⟨And.right,fun h => ⟨e.1 _ h,h⟩⟩
  have a : read M (read M μ i.v) (read M X i.v) = CutOne M := (s.2 i).one
  rw [a,q _ u,q _ f] at r
  rw [r]
  exact cut_add_mono k k k ((s.2 i).cuts _ f) (fun _ x => x) ((z.2 i).2.2.2 b).2

theorem old_null (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (m : ProductLaw M X Dm μ M.omega ν) (z : Trials M X Dm E μ Z)
    (inf : ¬ ∃ h, EventuallyErgodic M X Dm E μ h) (n : N M) : read M ν (onward M X Z n) = M.empty := by
  have o : M.sub M.omega M.omega := fun _ x => x
  have t := onward_event p z n
  have l := m.1.cuts _ t
  have b := pi_bound p o m.1 t
  have d : M.sub (CutAdd M (read M ν (onward M X Z n)) (read M ν (onward M X Z n)))
      (read M ν (onward M X Z n)) := by
    apply window_inf ad p s m z n (cutAdd_mem l l)
    intro k
    have ex : ∃ i : N M, plus n k ≤ i ∧ ¬ RowErgodic M X Dm E μ i := by
      by_contra no
      exact inf ⟨plus n k,fun i e => by by_contra r;exact no ⟨i,e,r⟩⟩
    obtain ⟨i,g,f⟩ := ex
    have w (j : N M) := window_event (I:=M.omega) p z n j (fun x _ => x.ok)
    have v := pi_mono p o m.1 t (w (S i)) (fun _ h => (window_limit _ _ _ _).mp h _)
    rw [separate_row ad p s m z n i (ll (leP _ _) g)] at v
    have u := m.1.cuts _ (w i)
    have c := (s.2 i).cuts _ (z.2 i).1
    have r := cut_add_mono l l (cutMul_mem u c) (cutMul_mem u c) v v
    rw [←cut_left_distrib u c c] at r
    have y := cut_left_scale_mono u (cutAdd_mem c c) (cutOne_mem M) (double_bound p s z i f)
    rw [cut_mul_one u] at y
    have j := pi_mono p o m.1 (w i) (w k) (window_decreases _ _ _ (ll (leQ _ _) g))
    exact fun _ h => j _ (y _ (r _ h))
  apply bounded_cancel l (numerical_zero M) l b (fun _ h => (M.empty_spec _ h).elim) b
  rw [cutAdd_comm (numerical_zero M) l,cut_add_zero l]
  exact M.ext _ _ fun x => ⟨d x,cut_add_increasing l l x⟩

end IU8101.FO.Probability
