module
public import Decode8
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Local

variable {n : ℕ} {G : Point n → Prop}

abbrev Full (n : ℕ) := Space (n + width n)
def readPoint (z : Full n) := decode n (front n (width n) z)

def locus (G : Point n → Prop) := {z : Full n |
  cube (front n (width n) z) ∧ raw G (back n (width n) z) (readPoint z)}

theorem locus_def (hG : Form false (pointVars n) G) (ht : ∀ p, G p → Torus p.2) :
    Def (locus G) := by
  have hx := identity (n + width n)
  have hr := back_tuple (n := n) (k := width n) hx
  have hv := front_tuple (n := n) (k := width n) hx
  let U := vars (n + width n)
  have h (i) : Expr true U (fun z => coords (readPoint (n := n) z) i) := decoded_expr hv i
  have hp : Pred U (fun z => G (readPoint z)) := by
    apply hG.subst_input (by simp) (readPoint (n := n))
    rintro _ ⟨i,rfl⟩
    exact h i
  have he : Pred U (fun z => ∀ j, (readPoint (n := n) z).1 j =
      Complex.log ((readPoint (n := n) z).2 j) + (back n (width n) z j:ℂ)*turn) :=
    Form.all _ fun j => Form.eq (h (.inl j))
      ((Expr.log rfl (h (.inr j))).add ((hr j).mul (.const _)))
  apply ((cube_term hv).conj (hp.conj he)).congr
  intro z
  refine and_congr_right fun _ => and_congr_right fun hg => forall_congr' fun j => ?_
  exact (sub_eq_iff_eq_add.symm.trans (stripExp_iff (ht _ hg j)).symm)

theorem decode_graph (C : Chart n (n + width n)) :
    Form true (joint (vars C.q) (joint (vars n) (pointVars n))) (fun z =>
      cube z.1 ∧ z.2.1 ∈ C.S ∧ readPoint (n := n) (C.f z.2.1 z.1) = z.2.2) := by
  let U := joint (vars C.q) (joint (vars n) (pointVars n))
  let A := Space C.q × Space n × Point n
  have hv : Tuple U (fun z => z.1) := fun i => .var (Or.inl ⟨_,⟨i,rfl⟩,rfl⟩)
  have hr : Tuple U (fun z => z.2.1) := fun i => .var (Or.inr ⟨_,Or.inl ⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩)
  have hp (i) : Expr true U (fun z => coords z.2.2 i) :=
    .var (Or.inr ⟨_,Or.inr ⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩)
  let P := fun (a : A) (x : Full n) =>
    ((cube a.1 ∧ a.2.1 ∈ C.S) ∧ C.f a.2.1 a.1 = x) ∧
      ∀ i, coords (readPoint (n := n) x) i = coords a.2.2 i
  have h : Pred U (fun a => ∃ x, P a x) := by
    apply exV P
    have hx := read_tuple U (n + width n)
    refine (C.graph (wv hr _) (wv hv _) hx).conj ?_
    apply Form.all
    intro i
    exact Form.eq (decoded_expr (front_tuple (n := n) (k := width n) hx) i)
      ((hp i).subst_input id Prod.fst fun f hf => .var (Or.inl ⟨_,hf,rfl⟩))
  apply h.congr
  intro z
  constructor
  · rintro ⟨_,⟨⟨ha,hb⟩,rfl⟩,he⟩
    exact ⟨ha,hb,Prod.ext (funext fun j => he (.inl j)) (funext fun j => he (.inr j))⟩
  rintro ⟨ha,hb,e⟩
  exact ⟨_,⟨⟨ha,hb⟩,rfl⟩,fun i => congrArg (fun p => coords p i) e⟩

def realize (C : Chart n (n + width n)) (hc : C.Into (locus G)) : WitnessStrip n where
  S := C.S
  base := C.base
  q := C.q
  f r v := readPoint (n := n) (C.f r v)
  graph := decode_graph C
  vertical r hr := (decode_cont n).comp
    ((front_cont n (width n)).comp_continuousOn (C.vertical r hr))
    (fun v hv => (hc r hr v hv).1)
  horizontal v hv := (decode_cont n).comp
    ((front_cont n (width n)).comp_continuousOn (C.horizontal v hv))
    (fun r hr => (hc r hr v hv).1)

/-- The requested raw witness cover follows from scalar uniform finiteness
alone. No dimension-positive chart, smoothness or projection hypothesis. -/
theorem witness_cells_of_unary (u : Unary) (hG : Form false (pointVars n) G)
    (ht : ∀ p, G p → Torus p.2) : RawCells G := by
  classical
  obtain ⟨ι,I,C,hc⟩ := tower (n := n) (k := width n) u (locus_def hG ht) (fun _ h => h.1)
  have hm (i) : (C i).Into (locus G) :=
    fun r hr v hv => ((hc _ _).mpr ⟨i,hr,v,hv,rfl⟩).1
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι,fun j => realize (C (e.symm j)) (hm _),fun r p => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨v,hv,hd⟩ := decode_onto p
    obtain ⟨y,hr,he⟩ := assemble r v
    have hpt : readPoint (n := n) y = p := by rw [readPoint,he,hd]
    have hy : y ∈ locus G := ⟨he.symm ▸ hv,by rw [hr,hpt]; exact h⟩
    obtain ⟨i,hi,t,ht',et⟩ := (hc _ _).mp ⟨hy,hr⟩
    have hhit (l : ι) (eq : l = i) : r ∈ (C l).S ∧ ∃ v, cube v ∧
        readPoint (n := n) ((C l).f r v) = p := by
      subst l
      exact ⟨hi,t,ht',(congrArg (readPoint (n := n)) et).trans hpt⟩
    exact ⟨e i,hhit _ (e.symm_apply_apply i)⟩
  rintro ⟨j,hj,t,ht',rfl⟩
  obtain ⟨hy,hr⟩ := (hc r _).mpr ⟨e.symm j,hj,t,ht',rfl⟩
  have he := hy.2
  rw [hr] at he
  exact he

end EAC.ResultI.Count.HP.Local
end
