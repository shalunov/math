import IU881Sets
open IU16410 IU823FO Classical
noncomputable section
namespace IU881
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i : Γ → N M}


theorem rowV (hr : RV A r) (hi : Num A i) : RV A (fun x => row M (r x) (i x)) := by
  apply RV.view
  apply vcut (V.const _)
  exact (hi.up.cp (Num.norm (V.last _))).v.mem hr.up.v

theorem row_spec (z : Real M) (i j : N M) :
    M.mem j.v (row M z i).v ↔ M.mem (cp i j).v z.v := by
  let t := cut M M.omega fun n => M.mem (cp i (asN M n)).v z.v
  have e (x) : M.mem x t ↔ M.mem x M.omega ∧ M.mem (cp i (asN M x)).v z.v :=
    mem_cut _ (by fd) _
  have h : M.sub t M.omega := fun x hx => ((e x).mp hx).1
  change M.mem j.v (view M t).v ↔ _
  rw [view_eq (⟨t,h⟩ : Real M)]
  exact (e _).trans (by rw [asN_v,and_iff_right j.ok])

theorem bitV (hr : RV A r) (hi : Num A i) : Num A (fun x => bit (r x) (i x)) :=
  hr.bit.call hi

theorem joinV (hr : RV A r) (hs : RV A s) : RV A (fun a => join (r a) (s a)) := by
  apply V.spec (r:=fun a x => x = (view M x).v ∧ Join (r a) (s a) (view M x))
  · apply D.and; · sets881
    apply D.allN
    have n := Num.norm (V.last A.up)
    have v := (RV.view (V.last A)).up
    exact ((bitV v (n.add n)).eq (bitV hr.up.up n)).and
          ((bitV v (n.add n).s).eq (bitV hs.up.up n))
  · intro a x
    constructor
    · rintro ⟨e,h⟩
      refine e.trans (congrArg Real.v (Real.by_bit ?_))
      intro j
      rcases parity j with ⟨k,rfl|rfl⟩
      · exact (h k).1.trans ((join_spec _ _ k).1.symm)
      · exact (h k).2.trans ((join_spec _ _ k).2.symm)
    · rintro rfl
      rw [view_eq]; exact ⟨rfl,join_spec _ _⟩

theorem vectorV (I a : M.obj) (hr : RV A r) : V A (fun x => vector M I a (r x)) := by
  apply vgraph (V.const _)
  exact V.degree (joinV (RV.view ((V.const _).rd (V.last _)))
    (rowV hr.up (Num.norm (V.last _))))

theorem vector_maps (I a : M.obj) (z : Real M) :
    Maps M I (degrees M) (vector M I a z) :=
  maps_graph (V.degree (joinV (RV.view ((V.const _).rd (V.root M)))
    (rowV (RV.const _) (Num.norm (V.root M))))) (fun _ _ => in_degrees _)

theorem vector_in (I a : M.obj) (z : Real M) : M.mem (vector M I a z) (vectors M I) :=
  (mem_vectors _ _).mpr (vector_maps _ _ _)

theorem vector_get {I : M.obj} (a : M.obj) (z : Real M) {j} (hj : M.mem j I) :
    read M (vector M I a z) j = degree (join (view M (read M a j)) (row M z (asN M j))) :=
  rd_graph (V.degree (joinV (RV.view ((V.const _).rd (V.root M)))
    (rowV (RV.const _) (Num.norm (V.root M))))) hj

theorem extendsD (u : V A f) (v : V A g) (w : Num A i) :
    D A (fun x => extendsWord M (f x) (g x) (i x)) := by
  unfold extendsWord; sets881

theorem hitD (u : V A f) (v : V A g) (w : Num A i) :
    D A (fun x => hit M (f x) (g x) (i x)) := by
  unfold hit; apply D.ex; apply D.and; · sets881
  apply extendsD <;> sets881

theorem seenD (u : V A f) (v : V A g) (w : Num A i) :
    D A (fun x => seen M (f x) (g x) (i x)) := by
  unfold seen; apply D.and; · sets881
  apply D.exN; apply D.and; · sets881
  apply hitD <;> sets881

theorem budgetD (u : V A f) (w : Num A i) :
    D A (fun x => budget M (f x) (i x)) := by
  unfold budget
  repeat' first | with_reducible apply seenD | fs881

theorem fairD {p : Γ → Real M → Prop}
    (d : ∀ {Δ : Type u} {B : Ctx M Δ} (l : Δ → Γ) (t : Δ → Real M),
      B.Map A l → RV B t → D B fun x => p (l x) (t x)) :
    D A fun x => Fair M (p x) := by
  unfold Fair
  apply D.allN; apply D.ex; apply D.and
  · apply budgetD <;> sets881
  apply allR; apply D.imp
  · apply D.neg
    exact d _ _ (fun v hv => .inr ⟨_,.inr ⟨_,.inr ⟨v,hv,rfl⟩,rfl⟩,rfl⟩)
      (RV.view (V.last _))
  apply D.exN; apply hitD <;> sets881

theorem conesD {p : Γ → M.obj → Prop}
    (d : D A.up.up fun t => p t.1.1 (degree (view M t.2))) :
    D A fun x => cones M (p x) := by
  unfold cones; apply D.exR; apply allR; apply D.imp
  · sets881
  · exact d

theorem martinD : D (base M) (fun B => cones M (fun d => M.mem d B)) := by
  apply conesD; sets881

theorem coinsD (I a : M.obj) : D (base M) (fun B =>
    Fair M (fun z => M.mem (vector M I a z) B)) := by
  apply fairD
  intro Δ B l t u v
  exact (vectorV I a v).mem ((V.root _).pull u)

theorem outerD (I a : M.obj) : D (base M) (fun B =>
    cones M (fun d => Fair M (fun z => M.mem (M.ordered d (vector M I a z)) B))) := by
  apply conesD; apply fairD
  intro Δ B l t u v
  exact ((V.degree (RV.view ((V.last _).pull u))).ord (vectorV I a v)).mem
    ((V.root M).up.up.pull u)

theorem mem_martin (B : M.obj) : M.mem B (martin M) ↔
    M.sub B (degrees M) ∧ cones M (fun d => M.mem d B) := by
  unfold martin; rw [mem_cut _ martinD,M.power_spec]

theorem mem_coins (I a B : M.obj) : M.mem B (coins M I a) ↔
    M.sub B (vectors M I) ∧ Fair M (fun z => M.mem (vector M I a z) B) := by
  unfold coins; rw [mem_cut _ (coinsD _ _),M.power_spec]

theorem mem_outer (I a B : M.obj) : M.mem B (outer M I a) ↔
    M.sub B (cross M (degrees M) (vectors M I)) ∧
    cones M (fun d => Fair M (fun z => M.mem (M.ordered d (vector M I a z)) B)) := by
  unfold outer; rw [mem_cut _ (outerD _ _),M.power_spec]
end IU881
