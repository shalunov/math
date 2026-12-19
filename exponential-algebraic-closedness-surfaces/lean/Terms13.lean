module
public import Scalar13
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform
variable {b : Bool} {I α : Type} {n r : ℕ} {U : Set (α → ℂ)}

variable {f g r' : α → ℝ} {p q : α → Prop} {x : α → I → ℝ}

theorem c (d : ℝ) : T b U (fun _ => d) := .const _
theorem lt (a : T b U f) (d : T b U g) :
    Form b U (fun z => f z < g z) := Form.lt a d
theorem eq (a : T b U f) (d : T b U g) :
    Form b U (fun z => f z = g z) := (Form.eq a d).congr fun _ => Complex.ofReal_inj
theorem imp (a : Form b U p) (d : Form b U q) :
    Form b U (fun z => p z → q z) := (a.conj d.neg).neg.congr fun _ => by tauto
theorem either (a : Form b U p) (d : Form b U q) :
    Form b U (fun z => p z ∨ q z) := (a.neg.conj d.neg).neg.congr fun _ => by tauto

theorem sub (a : T b U f) (d : T b U g) : T b U (fun z => f z - g z) := by
  simpa only [T,Complex.ofReal_add,Complex.ofReal_neg,neg_one_mul,sub_eq_add_neg]
    using a.add ((Expr.const (-1)).mul d)
theorem div (a : T b U f) (d : T b U g) : T b U (fun z => f z / g z) := by
  simpa only [T,Complex.ofReal_div] using a.div d
theorem close (a : T b U f) (d : T b U g) (e : T b U r') :
    Form b U (fun z => dist (f z) (g z) < r' z) := by
  apply ((lt (sub a d) e).conj (lt (sub d a) e)).congr
  intro z
  rw [Real.dist_eq,abs_lt]
  constructor <;> intro h <;> constructor <;> linarith

theorem w (a : T b U f) : T b (extra U 1) (fun z => f z.1) :=
  a.subst_input id Prod.fst fun v hv => .var (.inl ⟨v,hv,rfl⟩)
theorem wv (a : V b U x) : V b (extra U 1) (fun z => x z.1) := fun i => w (a i)
theorem fresh (b : Bool) (U : Set (α → ℂ)) :
    T b (extra U 1) (fun z => Local.readV z.2 0) := .re (.var (.inr ⟨.inl 0,rfl⟩))
theorem ex (P : α → ℝ → Prop)
    (h : Form b (extra U 1) (fun z => P z.1 (Local.readV z.2 0))) :
    Form b U (fun z => ∃ t, P z t) := by
  apply (Form.ex h).congr
  exact fun _ => ⟨fun ⟨_,hp⟩ => ⟨_,hp⟩,fun ⟨x,hx⟩ => ⟨(fun _ => (x:ℂ),0),hx⟩⟩
theorem allR (P : α → ℝ → Prop)
    (h : Form b (extra U 1) (fun z => P z.1 (Local.readV z.2 0))) :
    Form b U (fun z => ∀ t, P z t) :=
  (ex (fun a x => ¬P a x) h.neg).neg.congr fun _ => not_exists_not

def MapR (b : Bool) (F : (I → ℝ) → ℝ → ℝ) :=
  ∀ {α : Type} {U : Set (α → ℂ)} {x : α → I → ℝ} {t y : α → ℝ},
    V b U x → T b U t → T b U y → Form b U (fun a => F (x a) (t a) = y a)

variable {F : (I → ℝ) → ℝ → ℝ} {t y : α → ℝ}

theorem plug (h : MapR b F) (hx : V b U x) (ht : T b U t) (P : α → ℝ → Prop)
    (hp : Form b (extra U 1) (fun z => P z.1 (Local.readV z.2 0))) :
    Form b U (fun a => P a (F (x a) (t a))) := by
  apply (ex (fun a v => F (x a) (t a) = v ∧ P a v)
    ((h (wv hx) (w ht) (fresh b U)).conj hp)).congr
  exact fun _ => by simp

theorem deriv_test (h : MapR b F) (hx : V b U x) (ht : T b U t) (hy : T b U y) :
    Form b U (fun a => HasDerivAt (F (x a)) (y a) (t a)) := by
  simp only [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhdsWithin_nhds,
    mem_compl_iff,mem_singleton_iff,slope_fun_def_field]
  apply allR
  refine imp (lt (c 0) (fresh b U)) ?_
  apply ex
  refine (lt (c 0) (fresh b _)).conj ?_
  apply allR
  refine imp (eq (fresh b _) (w (w (w ht)))).neg
    (imp (close (fresh b _) (w (w (w ht))) (w (fresh b _))) ?_)
  apply plug h (wv (wv (wv hx))) (fresh b _)
    (fun a v => dist ((v - F (x a.1.1.1) (t a.1.1.1)) /
      (Local.readV a.2 0 - t a.1.1.1)) (y a.1.1.1) < Local.readV a.1.1.2 0)
  apply plug h (wv (wv (wv (wv hx)))) (w (w (w (w ht))))
    (fun a v => dist ((Local.readV a.2 0 - v) /
      (Local.readV a.1.2 0 - t a.1.1.1.1)) (y a.1.1.1.1) < Local.readV a.1.1.1.2 0)
  exact close (div (sub (w (fresh b _)) (fresh b _))
    (sub (w (w (fresh b _))) (w (w (w (w (w ht)))))))
    (w (w (w (w (w hy))))) (w (w (w (w (fresh b _)))))

theorem MapR.smooth (h : MapR b F) :
    Test b (fun x t => DifferentiableAt ℝ (F x) t) := by
  intro α U x t hx ht
  apply (ex (fun a v => HasDerivAt (F (x a)) v (t a))
    (deriv_test h (wv hx) (w ht) (fresh b _))).congr
  exact fun _ => ⟨fun ⟨_,ha⟩ => ha.differentiableAt, fun ha => ⟨_,ha.hasDerivAt⟩⟩

theorem MapR.derive (h : MapR b F) : MapR b (fun x => deriv (F x)) := by
  intro α U x t y hx ht hy
  apply (either (deriv_test h hx ht hy) ((h.smooth hx ht).neg.conj (eq (c 0) hy))).congr
  intro a
  constructor
  · rintro (ha|⟨ha,he⟩)
    · exact ha.deriv
    exact (deriv_zero_of_not_differentiableAt ha).trans he
  intro he
  by_cases ha : DifferentiableAt ℝ (F (x a)) (t a)
  · exact .inl (he ▸ ha.hasDerivAt)
  exact .inr ⟨ha,(deriv_zero_of_not_differentiableAt ha).symm.trans he⟩

theorem MapR.negative (h : MapR b F) : Test b (fun x t => F x t < 0) := by
  intro α U x t hx ht
  exact plug h hx ht (fun _ v => v < 0) (lt (fresh b _) (c 0))

end EAC.ResultI.Count.HP.Uniform
end
