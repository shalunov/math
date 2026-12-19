module
public import Unary
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI.Count.HP.Local

variable {n : ℕ} {S : Set (Space n)} {α : Type} {U : Set (α → ℂ)}

theorem add {x y : α → ℝ} (hx : Term U x) (hy : Term U y) :
    Term U (fun a => x a + y a) := by simpa only [Term,Complex.ofReal_add] using hx.add hy

theorem sub {x y : α → ℝ} (hx : Term U x) (hy : Term U y) :
    Term U (fun a => x a - y a) := by
  simpa only [Term,Complex.ofReal_add,Complex.ofReal_neg,neg_one_mul,sub_eq_add_neg]
    using hx.add ((Expr.const (-1)).mul hy)

theorem close {x y r : α → ℝ} (hx : Term U x) (hy : Term U y) (hr : Term U r) :
    Pred U (fun a => dist (x a) (y a) < r a) := by
  apply ((lt (sub hx hy) hr).conj (lt (sub hy hx) hr)).congr
  intro a
  rw [Real.dist_eq,abs_lt]
  constructor <;> intro h <;> constructor <;> linarith

def box (x y : Space n) (r : ℝ) := ∀ i, dist (x i) (y i) < r

theorem box_iff {x y : Space n} {r : ℝ} (hr : 0 < r) :
    box x y r ↔ dist x y < r := by
  rw [dist_eq_norm,pi_norm_lt_iff hr]
  simp only [box,Real.dist_eq,Pi.sub_apply,Real.norm_eq_abs]

theorem box_form {x y : α → Space n} {r : α → ℝ}
    (hx : Tuple U x) (hy : Tuple U y) (hr : Term U r) :
    Pred U (fun a => box (x a) (y a) (r a)) :=
  Form.all _ fun i => close (hx i) (hy i) hr

theorem interior_form (hS : Def S) : Def (interior S) := by
  let P := fun (x : Space n) (r : ℝ) => 0 < r ∧ ∀ y : Space n, box y x r → y ∈ S
  have h : Pred (vars n) (fun x => ∃ r, P x r) := by
    apply exR P
    let r := read_tuple (vars n) 1 0
    refine (lt (lit 0) r).conj ?_
    apply allV (fun (a : Space n × Point 1) y => box y a.1 (readV a.2 0) → y ∈ S)
    exact impl (box_form (read_tuple _ n) (wv (wv (identity n) 1) n) (wc r n))
      (at_tuple hS (read_tuple _ n))
  apply h.congr
  intro x
  rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff]
  exact ⟨fun ⟨r,hr,ha⟩ => ⟨r,hr,fun _ hy => ha _ ((box_iff hr).mpr hy)⟩,
    fun ⟨r,hr,ha⟩ => ⟨r,hr,fun _ hy => ha ((box_iff hr).mp hy)⟩⟩

def Thin (n : ℕ) :=
  ∀ S : Set (Space n), Def S → interior S = ∅ → interior (closure S) = ∅

theorem misses (h : Thin n) (hS : Def S) (he : interior S = ∅) :
    ∀ᶠ x in residual (Space n), x ∉ closure S :=
  residual_of_dense_open isClosed_closure.isOpen_compl
    (interior_eq_empty_iff_dense_compl.mp (h S hS he))

theorem stable (h : Thin n) (hS : Def S) :
    ∀ᶠ x in residual (Space n), x ∈ closure S → x ∈ S := by
  let B := Sᶜ \ interior Sᶜ
  have hb : Def B := Form.conj (Form.neg hS) (Form.neg (interior_form (S := Sᶜ) (Form.neg hS)))
  have he : interior B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun _ hx => (interior_subset hx).2 (interior_mono sdiff_subset hx)
  filter_upwards [misses h hb he] with x hx hs
  by_contra hn
  exact hx (subset_closure (show x ∈ B from ⟨hn,by rw [interior_compl]; exact fun h => h hs⟩))

def join (n : ℕ) : ℝ × Space n ≃ₜ Space (n+1) where
  toEquiv := Fin.consEquiv (fun _ : Fin (n+1) => ℝ)
  continuous_toFun := Continuous.finCons (A := fun _ : Fin (n+1) => ℝ) continuous_fst continuous_snd
  continuous_invFun := (continuous_apply 0).prodMk (continuous_pi fun j => continuous_apply j.succ)

def sectionSet (P : Space n → ℝ → Prop) : Set (Space (n+1)) :=
  {z | P (fun i => z i.succ) (z 0)}

theorem at_put {P : Space n → ℝ → Prop} {t x} : put t x ∈ sectionSet P ↔ P x t := by
  simp only [put,sectionSet,mem_ofPred_eq,Fin.cons_zero,Fin.cons_succ]

theorem empty_rectangle {P : Space n → ℝ → Prop}
    (he : interior (sectionSet P) = ∅) {a b : ℝ} (hab : a < b) :
    interior {x | ∀ t ∈ Ioo a b, P x t} = ∅ := by
  by_contra hn
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hn
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hab
  have e : (t,x) ∈ (join n) ⁻¹' interior (sectionSet P) := by
    rw [Homeomorph.preimage_interior]
    apply interior_maximal _ (isOpen_Ioo.prod isOpen_interior) (show (t,x) ∈
      Ioo a b ×ˢ interior {x | ∀ t ∈ Ioo a b, P x t} from ⟨ht,hx⟩)
    exact fun z hz => at_put.mpr (interior_subset hz.2 _ hz.1)
  rw [he] at e
  exact e
end EAC.ResultI.Count.HP.Local
end
