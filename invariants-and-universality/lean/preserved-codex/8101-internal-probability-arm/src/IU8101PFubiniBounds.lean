import IU8101PCell
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I J μ ν ξ ζ E H T c : M.obj}

def CellBound (M : Model.{u}) (X Dm C I J ν ξ ζ E c : M.obj) (n : N M) :=
  ∀ B, Cell M Dm C I B n → Event (piChart M X Dm I) B →
    (∀ x, M.mem x B → M.sub c (mass M X I J ζ E x)) →
    M.sub (CutMul M (read M ξ B) c) (read M ν (portion M X I B E))

theorem cellBoundD (X Dm C I J ν ξ ζ E c : M.obj) {n : Γ → N M} (v : Num A n) :
    D A (fun z => CellBound M X Dm C I J ν ξ ζ E c (n z)) := by
  apply D.all
  have b := V.last A
  apply D.imp (cellD Dm C I b v.up)
  apply D.imp (eventD X Dm I b)
  apply D.imp
  · apply D.all
    have x := V.last A.up
    apply D.imp (x.mem b.up)
    apply D.all
    exact ((V.last _).mem (V.const _)).imp ((V.last _).mem (vMass _ _ _ _ (V.const _) x.up))
  apply D.all
  exact ((V.last _).mem (vCutOp true ((V.const ξ).rd b.up) (V.const _))).imp
    ((V.last _).mem ((V.const ν).rd (vPortion X I b.up (V.const _))))

theorem portion_add (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (m : ChartLaw (piChart M X Dm M.omega) ν) (e : Event (piChart M X Dm M.omega) E)
    (b : Event (piChart M X Dm I) H) (t : Event (piChart M X Dm I) T) (l : M.sub T H) :
    read M ν (portion M X I H E) = CutAdd M (read M ν (portion M X I (ClopenDiff M H T) E))
      (read M ν (portion M X I T E)) := by
  have h : M.sub (portion M X I T E) (portion M X I H E) := by
    intro z
    rw [portion_spec,portion_spec]
    exact fun w => ⟨⟨w.1.1,l _ w.1.2⟩,w.2⟩
  have d : ClopenDiff M (portion M X I H E) (portion M X I T E) = portion M X I (ClopenDiff M H T) E := by
    apply M.ext
    intro z
    simp only [clopenDiff_spec,portion_spec]
    tauto
  rw [pi_diff p (fun _ k => k) m (portion_event a b e) (portion_event a t e) h,d]

theorem cell_coarsen (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (m : ChartLaw (piChart M X Dm M.omega) ν) (h : ChartLaw (piChart M X Dm I) ξ)
    (e : Event (piChart M X Dm M.omega) E) (r : M.mem c (NumberCuts M)) {i : N M}
    (ih : CellBound M X Dm C I J ν ξ ζ E c (S i)) : CellBound M X Dm C I J ν ξ ζ E c i := by
  intro B b y l
  obtain ⟨T,t,u,w,z⟩ := bit_split p y b
  have f := diff_event y t
  have k := h.cuts _ f
  have j := h.cuts _ t
  rw [portion_add p a m e y t u,pi_diff p a h y t u,cutMul_comm (cutAdd_mem k j) r,
    cut_left_distrib r k j,cutMul_comm r k,cutMul_comm r j]
  exact cut_add_mono (cutMul_mem k r) (cutMul_mem j r) (m.cuts _ (portion_event a f e))
    (m.cuts _ (portion_event a t e))
    (ih _ z f (fun _ v => l _ ((clopenDiff_spec _ _ _).mp v).1)) (ih _ w t (fun _ v => l _ (u _ v)))

theorem clopen_bound (p : Codes M X Dm C R) (s : Supplied M X Dm μ) (a : Split M I J)
    (m : ProductLaw M X Dm μ M.omega ν) (h : ProductLaw M X Dm μ I ξ)
    (t : ProductLaw M X Dm μ J ζ) (e : InternallyClopen M E) :
    LayerBound M X Dm I J ν ξ ζ (back M (Part M X M.omega) (pack M Dm C M.omega) E) := by
  let Y := back M (Part M X M.omega) (pack M Dm C M.omega) E
  have y : Event (piChart M X Dm M.omega) Y := stream_native (pi_stream p _) (clopen_native e)
  obtain ⟨n,v⟩ := e.2
  intro H b c r l
  let P := fun j : N M => ∀ i : N M, n ≤ plus i j → CellBound M X Dm C I J ν ξ ζ Y c i
  have d : D (base M) (fun z => P (asN M z)) := by
    apply D.allN
    have i := Num.norm (V.last (base M))
    exact ((Num.const _).le (i.add (Num.norm (V.root M)).up)).imp (cellBoundD _ _ _ _ _ _ _ _ _ _ i)
  have z : P 0 := by
    intro i q B u f j
    rw [p0] at q
    by_cases k : ∃ x, M.mem x B
    · obtain ⟨x,hx⟩ := k
      have w := cell_portion a p f hx u (tapeLocal_mono v q)
      have o := section_event p a y (f.1 _ hx)
      unfold Y
      rw [w,independent p s a m h t f o]
      exact cut_mul_mono_right_slice (h.1.cuts _ f) r (t.1.cuts _ o) (j _ hx)
    have g : B = M.empty := M.ext _ _ fun x => iff_of_false (fun w => k ⟨_,w⟩) (M.empty_spec x)
    rw [g,h.1.empty,cutMul_comm (numerical_zero M) r,cut_mul_zero r]
    exact fun _ w => (M.empty_spec _ w).elim
  have w (j : N M) (ih : P j) : P (S j) := by
    intro i g
    apply cell_coarsen p a.1 m.1 h.1 y r
    apply ih
    rwa [sp,←ps]
  exact D.ind (r:=P) d z w n 0 (leQ _ _) H (fun _ _ _ _ i hi => (lt0 i hi).elim) b l

theorem fubini_lower (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : Split M I J) (m : ProductLaw M X Dm μ M.omega ν)
    (h : ProductLaw M X Dm μ I ξ) (t : ProductLaw M X Dm μ J ζ)
    (e : Event (piChart M X Dm M.omega) E) : LayerBound M X Dm I J ν ξ ζ E :=
  by_clopen p (fun _ b => b) (fun v => layerD _ _ _ _ _ _ _ v)
    (fun _ u => clopen_bound p s a m h t u)
    (fun _ _ g b l => l.elim (fun w => layer_up ad p s a m h t g b w)
      (fun w => layer_down ad p s a m h t g b w)) e

end IU8101.FO.Probability
