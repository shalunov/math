import IU851Statement
open IU16410 IU823FO
noncomputable section
namespace IU851
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

theorem cut_spec (X : M.obj) {p : M.obj → Prop} (d : D (base M) p) (x : M.obj) :
    M.mem x (Cut M X p) ↔ M.mem x X ∧ p x := by
  obtain ⟨b,h⟩ := sep X d
  unfold Cut
  rw [pick_spec (p:=fun b => ∀ t, M.mem t b ↔ M.mem t X ∧ p t) h
    (fun z hz => M.ext z b fun t => (hz t).trans (h t).symm)]
  exact h x

theorem mem_pre (q A x : M.obj) :
    M.mem x (pre M q A) ↔ M.mem x (C M) ∧ M.mem (read M q x) A :=
  cut_spec _ ((V.rd (V.const q) (V.root M)).mem (V.const A)) _

theorem mem_fibre (q y x : M.obj) :
    M.mem x (fibre M q y) ↔ M.mem x (C M) ∧ read M q x = y :=
  cut_spec _ ((V.rd (V.const q) (V.root M)).eq (V.const y)) _

theorem mem_compl (X A x : M.obj) :
    M.mem x (compl M X A) ↔ M.mem x X ∧ ¬ M.mem x A :=
  cut_spec _ (((V.root M).mem (V.const A)).neg) _

theorem mem_meet (A B x : M.obj) :
    M.mem x (meet M A B) ↔ M.mem x A ∧ M.mem x B :=
  cut_spec _ ((V.root M).mem (V.const B)) _

theorem mem_cup (A B x : M.obj) :
    M.mem x (cup M A B) ↔ M.mem x A ∨ M.mem x B := by
  simp only [cup,M.union_spec,M.pair_spec]
  constructor
  · rintro ⟨z,rfl|rfl,h⟩
    · exact .inl h
    · exact .inr h
  · rintro (h|h)
    · exact ⟨A,.inl rfl,h⟩
    · exact ⟨B,.inr rfl,h⟩

theorem mem_row (Y H r y : M.obj) :
    M.mem y (row M Y H r) ↔ M.mem y Y ∧ M.atPair H r y :=
  cut_spec _ (((V.const r).ord (V.root M)).mem (V.const H)) _

theorem mem_col (H y r : M.obj) :
    M.mem r (col M H y) ↔ M.mem r (C M) ∧ M.atPair H r y :=
  cut_spec _ (((V.root M).ord (V.const y)).mem (V.const H)) _

theorem row_def (Y H : M.obj) : V (base M) (row M Y H) := by
  apply V.spec (r:=fun r B => ∀ y, M.mem y B ↔ M.mem y Y ∧ M.atPair H r y)
  · unfold Sets.atPair
    fo
  intro r B
  exact ⟨fun h => M.ext B _ fun y => (h y).trans (mem_row Y H r y).symm,
    by rintro rfl; exact mem_row _ _ _⟩

theorem mem_hit (Y W H r : M.obj) :
    M.mem r (hit M Y W H) ↔ M.mem r (C M) ∧ M.mem (row M Y H r) W :=
  cut_spec _ ((row_def Y H).mem (V.const W)) _

theorem pre_sub (q A : M.obj) : M.sub (pre M q A) (C M) :=
  fun x hx => ((mem_pre q A x).mp hx).1
theorem row_sub (Y H r : M.obj) : M.sub (row M Y H r) Y :=
  fun y hy => ((mem_row Y H r y).mp hy).1

theorem pre_compl {q Y : M.obj} (hq : Surjection M Y q) (A : M.obj) :
    pre M q (compl M Y A) = compl M (C M) (pre M q A) := by
  apply M.ext
  intro x
  rw [mem_pre,mem_compl,mem_compl,mem_pre]
  exact ⟨fun h => ⟨h.1,fun k => h.2.2 k.2⟩,
    fun h => ⟨h.1,hq.1.2 _ h.1,fun k => h.2 ⟨h.1,k⟩⟩⟩

theorem pre_injective {q Y A B : M.obj} (hq : Surjection M Y q) (ha : M.sub A Y)
    (hb : M.sub B Y) (e : pre M q A = pre M q B) : A = B := by
  have aux (y : M.obj) (hy : M.mem y Y) : M.mem y A ↔ M.mem y B := by
    obtain ⟨x,hx,rfl⟩ := hq.2 y hy
    have a := mem_pre (M:=M) q A x
    rw [e,mem_pre,and_iff_right hx,and_iff_right hx] at a
    exact a.symm
  exact M.ext A B fun y => ⟨fun h => (aux y (ha y h)).mp h,fun h => (aux y (hb y h)).mpr h⟩

theorem choices {Y W : M.obj} (h : Ultra M Y W) {A B : M.obj}
    (a : M.mem A W) (b : M.mem B W) : ∃ x, M.mem x A ∧ M.mem x B := by
  apply Classical.byContradiction
  intro no
  have e : meet M A B = M.empty := M.ext _ _ fun x =>
    ⟨fun t => (no ⟨x,(mem_meet A B x).mp t⟩).elim,fun t => (M.empty_spec _ t).elim⟩
  exact h.bottom (e ▸ h.inter A B a b)

theorem empty_sub (X : M.obj) : M.sub M.empty X := fun x h => (M.empty_spec x h).elim

theorem one_ne_zero (M : Model.{u}) : M.one ≠ M.empty :=
  fun h => sn (0 : N M) (N.ext h)

theorem mem_ind (W A : M.obj) : ind M W A = M.one ↔ M.mem A W := by
  unfold ind
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (Ne.symm (one_ne_zero M)) (by assumption)

theorem graph_read {f x y : M.obj} {P : M.obj → Prop} {g : M.obj → M.obj}
    (h : ∀ t, M.mem t f ↔ ∃ a, P a ∧ t = M.ordered a (g a)) (hx : P x)
    (he : g x = y) : read M f x = y := by
  subst y
  apply pick_spec (p:=M.atPair f x) ((h _).mpr ⟨x,hx,rfl⟩)
  intro z hz
  obtain ⟨a,_,e⟩ := (h _).mp hz
  obtain ⟨rfl,eq⟩ := op_inj (M:=M) e
  exact eq

end IU851
