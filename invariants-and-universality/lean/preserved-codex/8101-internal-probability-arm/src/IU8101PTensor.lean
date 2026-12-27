import IU8101PSections
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I J G μ ν ξ ζ : M.obj}

theorem original_weights (s : Supplied M X Dm μ) (g : Factors M X Dm I G) :
    IU882.Maps M M.omega (NumberCuts M) (weights M μ G) := by
  refine ⟨(weights_spec _ _).1,fun i h => ?_⟩
  rw [(weights_spec _ _).2 _ h]
  exact (s.2 ⟨i,h⟩).cuts _ (g.2.1 ⟨i,h⟩)

theorem exchange {a b c d : M.obj} (i : M.mem a (NumberCuts M)) (j : M.mem b (NumberCuts M))
    (k : M.mem c (NumberCuts M)) (l : M.mem d (NumberCuts M)) :
    CutMul M (CutMul M a b) (CutMul M c d) = CutMul M (CutMul M a c) (CutMul M b d) := by
  rw [cut_mul_assoc i j (cutMul_mem k l),←cut_mul_assoc j k l,cutMul_comm j k,
    cut_mul_assoc k j l,←cut_mul_assoc i k (cutMul_mem j l)]

theorem prod_split {W H T : M.obj} (w : IU882.Maps M M.omega (NumberCuts M) W)
    (h : IU882.Maps M M.omega (NumberCuts M) H) (t : IU882.Maps M M.omega (NumberCuts M) T)
    (e : ∀ i : N M, read M W i.v = CutMul M (read M H i.v) (read M T i.v)) (n : N M) :
    prod M W n = CutMul M (prod M H n) (prod M T n) := by
  let P := fun i : N M => prod M W i = CutMul M (prod M H i) (prod M T i)
  have d : D (base M) (fun x => P (asN M x)) := by
    have i := Num.norm (V.root M)
    exact (vFoldProduct _ _ _ (V.const _) i).eq
      (vCutOp true (vFoldProduct _ _ _ (V.const _) i) (vFoldProduct _ _ _ (V.const _) i))
  have z : P 0 := by
    unfold P prod
    rw [fold_zero (numerical_product M) w,fold_zero (numerical_product M) h,
        fold_zero (numerical_product M) t,cut_mul_one (cutOne_mem M)]
  have a (i : N M) (ih : P i) : P (S i) := by
    unfold P at *
    rw [prod_next w,prod_next h,prod_next t,ih,e]
    exact exchange (fold_mem (numerical_product M) h i) (fold_mem (numerical_product M) t i)
        (h.2 _ i.ok) (t.2 _ i.ok)
  exact D.ind (r:=P) d z a n

theorem rectangle_split (s : Supplied M X Dm μ) (a : Split M I J)
    (m : ProductLaw M X Dm μ M.omega ν) (h : ProductLaw M X Dm μ I ξ)
    (t : ProductLaw M X Dm μ J ζ) (g : Factors M X Dm M.omega G) (n : N M) :
    read M ν (rect M X M.omega G n) =
      CutMul M (read M ξ (rect M X I G n)) (read M ζ (rect M X J G n)) := by
  rw [m.2 _ g,←mask_rect X I G,←mask_rect X J G,h.2 _ (mask_factors g I),t.2 _ (mask_factors g J)]
  apply prod_split (original_weights s g) (original_weights s (mask_factors g I))
    (original_weights s (mask_factors g J)) _ n
  intro i
  rw [(weights_spec _ _).2 _ i.ok,(weights_spec _ _).2 _ i.ok,(weights_spec _ _).2 _ i.ok,
      (mask_spec _ _ _).2,(mask_spec _ _ _).2]
  have e : read M (read M μ i.v) (read M X i.v) = CutOne M := (s.2 i).one
  have b := (s.2 i).cuts _ (g.2.1 i)
  by_cases l : M.mem i.v I
  · rw [ite_eq_left l,ite_eq_right (fun u => ((a.2 i.v).mp u).2 l),e,cut_mul_one b]
  rw [ite_eq_right l,ite_eq_left ((a.2 i.v).mpr ⟨i.ok,l⟩),e,cutMul_comm (cutOne_mem M) b,cut_mul_one b]

def glued (M : Model.{u}) (X I G H : M.obj) (n k : N M) :=
  tab M M.omega fun i => if M.mem i I then
    (if asN M i < n then read M G i else read M X i)
    else (if asN M i < k then read M H i else read M X i)

theorem glued_spec (X I G H : M.obj) (n k : N M) :
    On M M.omega (glued M X I G H n k) ∧ ∀ i : N M,
    read M (glued M X I G H n k) i.v = if M.mem i.v I then
      (if i < n then read M G i.v else read M X i.v)
      else (if i < k then read M H i.v else read M X i.v) := by
  have v := V.root M
  have j := Num.norm v
  have b := tab_spec M.omega (V.ite (v.mem (V.const I))
    (V.ite (j.lt (Num.const n)) ((V.const G).rd v) ((V.const X).rd v))
    (V.ite (j.lt (Num.const k)) ((V.const H).rd v) ((V.const X).rd v)))
  refine ⟨b.1,fun i => ?_⟩
  unfold glued
  rw [b.2 _ i.ok,asN_v]

theorem glued_factors {H : M.obj} (g : Factors M X Dm I G) (h : Factors M X Dm J H)
    (n k : N M) : Factors M X Dm M.omega (glued M X I G H n k) := by
  refine ⟨(glued_spec _ _ _ _ _ _).1,fun i => ?_,fun i l => (l i.ok).elim⟩
  have b : Event (space M (read M X i.v) (read M Dm i.v)) (read M X i.v) :=
    open_event (fun _ w => w) (fun _ _ => ⟨0,fun y _ => y.property⟩)
  rw [(glued_spec _ _ _ _ _ _).2]
  split <;> split <;> first | exact g.2.1 i | exact h.2.1 i | exact b

theorem pad_rect {H : M.obj} {n k : N M} (l : n ≤ k)
    (e : ∀ i : N M, M.mem i.v I → read M H i.v =
      if i < n then read M G i.v else read M X i.v) :
    rect M X I H k = rect M X I G n := by
  apply M.ext
  intro x
  rw [rect_spec,rect_spec]
  apply and_congr_right
  intro hx
  constructor
  · intro b i u w
    have v := b i (tll u l) w
    rwa [e i w,ite_eq_left u] at v
  intro b i _ w
  rw [e i w]
  split
  · exact b _ ‹_› w
  exact ((mem_part _ _ _ _).mp hx).2 _ w

theorem rest_rect (a : Split M I J) {x : M.obj} (hx : M.mem x (Part M X M.omega))
    (G : M.obj) (n : N M) :
    M.mem x (rect M X M.omega G n) ↔
      M.mem (rest M I x) (rect M X I G n) ∧ M.mem (rest M J x) (rect M X J G n) := by
  rw [rect_spec,rect_spec,rect_spec,and_iff_right hx,and_iff_right (rest_mem a.1 hx),
    and_iff_right (rest_mem (tail_sub a) hx)]
  constructor
  · intro h
    constructor <;> intro i l hi <;> rw [(rest_spec _ _ _).2 _ hi] <;> exact h i l i.ok
  rintro ⟨b,c⟩ i l hi
  by_cases u : M.mem i.v I
  · have e := b i l u
    rwa [(rest_spec _ _ _).2 _ u] at e
  have w := (a.2 _).mpr ⟨hi,u⟩
  have e := c i l w
  rwa [(rest_spec _ _ _).2 _ w] at e

end IU8101.FO.Probability
