import IUActualIndiscernibleForcingTruth
import IUActualIndiscernibleClubTheory

/-!
# The same forcing, names, filter and formula at an elementary cut

The truth lemma at the earlier cut is obtained by finding names there
for extension witnesses at the very condition selected by the upper
truth lemma. No elementarity of forced extensions is assumed.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal.Forcing
open FirstOrder FirstOrder.Language IUActualGroundForcing Mark IndiscernibleClub
universe u
attribute [local instance] structureOnX

section Rebase
variable {M N : ZFSet.{u}} (P : InternalForcing M)

abbrev rebase (tr : N.IsTransitive) (c : P.carrier ∈ N) (o : P.orderCode ∈ N) : InternalForcing N :=
  ⟨fun h k => tr.mem_trans k h,P.carrier,P.orderCode,c,o,P.order_sub,P.refl,P.trans⟩

variable (tr : N.IsTransitive) (c : P.carrier ∈ N) (o : P.orderCode ∈ N) (G : Set P.Conditions)

theorem generic_down (sub : N ⊆ M) (hG : Generic P G) :
    Generic (rebase P tr c o) G :=
  ⟨hG.nonempty,hG.directed,hG.upward,fun h => hG.meets (sub h)⟩

theorem name_rebase (x : ZFSet.{u}) :
    HereditaryName (rebase P tr c o) x ↔ HereditaryName P x := by
  induction x using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h x ih =>
    rw [hereditaryName_iff,hereditaryName_iff]
    constructor
    · intro t z hz
      obtain ⟨y,p,rfl,n⟩ := t z hz
      exact ⟨y,p,rfl,(ih y (child_rank hz)).mp n⟩
    · intro t z hz
      obtain ⟨y,p,rfl,n⟩ := t z hz
      exact ⟨y,p,rfl,(ih y (child_rank hz)).mpr n⟩

theorem val_rebase (x : ZFSet.{u}) : val (rebase P tr c o) G x = val P G x := by
  induction x using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h x ih =>
    apply ZFSet.ext
    intro z
    rw [mem_val,mem_val]
    constructor
    · rintro ⟨y,p,h,hp,e⟩
      exact ⟨y,p,h,hp,e.trans (ih y (child_rank h))⟩
    · rintro ⟨y,p,h,hp,e⟩
      exact ⟨y,p,h,hp,e.trans (ih y (child_rank h)).symm⟩

theorem cut_names (z : ZFSet.{u}) :
    z ∈ extension (rebase P tr c o) G ↔ ∃ y ∈ N, HereditaryName P y ∧ z = val P G y := by
  simp only [mem_extension,name_rebase,val_rebase]

theorem extension_sub (sub : N ⊆ M) : extension (rebase P tr c o) G ⊆ extension P G := by
  intro z hz
  obtain ⟨y,hy,n,e⟩ := (cut_names P tr c o G z).mp hz
  exact (mem_extension P G z).mpr ⟨y,sub hy,n,e⟩

theorem val_rank (x : ZFSet.{u}) : (val P G x).rank ≤ x.rank := by
  induction x using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h x ih =>
    apply ZFSet.rank_le_iff.mpr
    intro z hz
    obtain ⟨y,p,h,_,rfl⟩ := (mem_val P G _ _).mp hz
    exact (ih y (child_rank h)).trans_lt (child_rank h)

end Rebase

variable {W : World.{u}} (P : InternalForcing W.X) (G : Set P.Conditions)
    {Y : ZFSet.{u}} (tr : Y.IsTransitive) (c : P.carrier ∈ Y) (o : P.orderCode ∈ Y)
    (elem : Elementary W.A Y W.A W.X) (hG : Generic P G)

include elem c in
theorem check_below {x : ZFSet.{u}} (hx : x ∈ Y) : checkName P x ∈ Y := by
  have v := DF.var.{u} (I := Fin 3)
  obtain ⟨ψ,hψ⟩ := check_def (v 1) (v 2) (v 0)
  let C : W.X := ⟨_,P.carrier_mem⟩
  let a : W.X := ⟨x,elem.choose hx⟩
  have spec (b : W.X) : ψ.Realize (Fin.cons b ![C,a]) ↔ b.val = checkName P x :=
    (hψ W _).trans (check_iff W P a.property)
  have early (i : Fin 2) : (![C,a] i).val ∈ Y := by
    cases i using Fin.cases with
    | zero => exact c
    | succ j => rw [Fin.eq_zero j]; exact hx
  obtain ⟨b,hb,eq⟩ := Schemas.witness elem ψ ![C,a] early
    ⟨⟨_,checkName_mem P W.groundChecks a.property⟩,(spec _).mpr rfl⟩
  exact (spec b).mp eq ▸ hb

include elem hG in
theorem extension_ordinals {a : Ordinal.{u}} (eq : Y = W.level W.A a) (i : Ordinal.{u}) :
    i.toZFSet ∈ extension (rebase P tr c o) G ↔ i < a := by
  rw [cut_names]
  constructor
  · rintro ⟨y,hy,_,t⟩
    rw [eq] at hy
    have h := (val_rank P G y).trans_lt ((ZFSet.rank_lt_of_mem hy).trans_eq (W.H.rank_eq _ _))
    rwa [← t,Ordinal.rank_toZFSet] at h
  · intro hi
    have hx : i.toZFSet ∈ Y := eq.symm ▸ (W.H.toZFSet_mem_iff _).mpr hi
    exact ⟨_,check_below P c elem hx,hereditary_checkName P _,(val_checkName P G hG.nonempty _).symm⟩

include hG in
theorem upper_ordinals (i : Ordinal.{u}) :
    i.toZFSet ∈ extension P G ↔ i < W.κ.ord := by
  rw [mem_extension]
  constructor
  · rintro ⟨y,hy,_,t⟩
    have h := (val_rank P G y).trans_lt ((ZFSet.rank_lt_of_mem hy).trans_eq (W.H.rank_eq _ _))
    rwa [← t,Ordinal.rank_toZFSet] at h
  · intro hi
    exact ⟨_,checkName_mem P W.groundChecks (W.index_mem hi),hereditary_checkName P _,
      (val_checkName P G hG.nonempty _).symm⟩

variable (t : W.X) (ht : t.val ∈ Y)

theorem block_tuple {m k : ℕ} (v : Val (Fin m) W) (w : Val (Fin k) W)
    (hv : ∀ i, (v i).val ∈ Y) (hw : ∀ i, (w i).val ∈ Y)
    (C O T : W.X) (ec : C.val ∈ Y) (eo : O.val ∈ Y) (et : T.val ∈ Y) :
    ∀ i, (tuple C O T v w i).val ∈ Y := by
  intro i
  unfold tuple Function.comp
  cases (Fintype.equivFin (Params m k)).symm i with
  | inl j =>
    cases j using Fin.cases with
    | zero => exact ec
    | succ j =>
      cases j using Fin.cases with
      | zero => exact eo
      | succ j => rw [Fin.eq_zero j]; exact et
  | inr j =>
    cases j with
    | inl j => exact hv j
    | inr j => exact hw j

include elem tr c o ht in
theorem name_witness {n : ℕ} (φ : language.Formula (Fin (n+1))) (p : P.Conditions)
    (v : Val (Fin n) W) (hv : ∀ i, (v i).val ∈ Y)
    (x : W.X) (hx : HereditaryName P x.val)
    (h : atP P t (Fin.cons x v) default (forces φ) p) :
    ∃ y : W.X, y.val ∈ Y ∧ HereditaryName P y.val ∧
      atP P t (Fin.cons y v) default (forces φ) p := by
  let shift (i : Fin (n+4)) := i.succ
  let j (i : Fin n) := shift (i.succ.succ.succ.succ)
  let I := Fin (n+4+1)
  have d := DF.var.{u} (I := I)
  have test := (name_def (d 1) (d 0)).and (express φ 1 2 3 (Fin.cons 0 j) Fin.elim0 4)
  obtain ⟨ψ,hψ⟩ := test
  let C : W.X := ⟨_,P.carrier_mem⟩
  let O : W.X := ⟨_,P.order_mem⟩
  let l : Val (Fin (n+4)) W := Fin.cons C (Fin.cons O (Fin.cons t (Fin.cons (cond P p) v)))
  have inY (i) : (l i).val ∈ Y := by
    unfold l
    induction i using Fin.cases with
    | zero => exact c
    | succ i =>
      rw [Fin.cons_succ]
      cases i using Fin.cases with
      | zero => exact o
      | succ i =>
        rw [Fin.cons_succ]
        cases i using Fin.cases with
        | zero => exact ht
        | succ i =>
          rw [Fin.cons_succ]
          cases i using Fin.cases with
          | zero => exact tr.mem_trans p.property c
          | succ i => rw [Fin.cons_succ]; exact hv i
  have spec (y : W.X) : ψ.Realize (Fin.cons y l) ↔
      HereditaryName P y.val ∧ atP P t (Fin.cons y v) default (forces φ) p := by
    refine (hψ W _).trans (and_congr (name_iff W P y.property) ?_)
    have eq : Fin.cons (α := fun _ => ↥W.X) y l ∘ Fin.cons (α := fun _ => I) 0 j =
        Fin.cons y v := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simp only [Function.comp_apply,Fin.cons_succ,j,shift,l]
    have ew : (Fin.cons (α := fun _ => ↥W.X) y l ∘ (Fin.elim0 : Fin 0 → I)) = default :=
      Subsingleton.elim _ _
    rw [eq,ew]
    rfl
  obtain ⟨y,hy,ty⟩ := Schemas.witness elem ψ l inY ⟨x,(spec x).mpr ⟨hx,h⟩⟩
  exact ⟨y,hy,(spec y).mp ty⟩

include hG elem ht in
theorem generic_elementary :
    Elementary (val P G t.val) (extension (rebase P tr c o) G)
      (val P G t.val) (extension P G) := by
  apply reflect_level (extension_sub P tr c o G elem.choose)
  intro n φ v hv h
  obtain ⟨x,hx⟩ := h
  obtain ⟨a,ha,na,xa⟩ := (mem_extension P G x.val).mp x.property
  choose b hb nb vb using fun i => (cut_names P tr c o G _).mp (hv i)
  let u : Val (Fin n) W := fun i => ⟨b i,elem.choose (hb i)⟩
  let y : W.X := ⟨a,ha⟩
  have test (z : extension P G) (s : W.X) (e : z.val = val P G s.val) :=
    truth P G t (Fin.cons s u) default hG φ (Fin.cons z v) default (by
      intro i
      cases i using Fin.cases with
      | zero => exact e
      | succ j => simp only [Fin.cons_succ]; exact vb j) (fun j => Fin.elim0 j)
  obtain ⟨p,hp,hf⟩ := (test x y xa).mp hx
  obtain ⟨s,hs,ns,ts⟩ := name_witness P tr c o elem t ht φ p u hb y na hf
  have low := (cut_names P tr c o G (val P G s.val)).mpr ⟨s.val,hs,ns,rfl⟩
  exact ⟨⟨_,extension_sub P tr c o G elem.choose low⟩,low,
    (test _ s rfl).mpr ⟨p,hp,ts⟩⟩

variable {m k : ℕ}

/-- The ground forcing formula is fixed before selecting the cut. -/
def forcingFormula (φ : language.BoundedFormula (Fin m) k) :
    language.Formula (Fin (size m k+1)) := (expressedFormula (express.{u} φ)).choose

include elem ht hG in
theorem cut_truth (φ : language.Formula (Fin m))
    (v : Fin m → ↥Y) (u : Fin m → ↥(extension (rebase P tr c o) G))
    (hu : ∀ i, (u i).val = val (rebase P tr c o) G (v i).val) :
    @Formula.Realize language _ (structureOn (val (rebase P tr c o) G t.val)
      (extension (rebase P tr c o) G)) _ φ u ↔
      ∃ p ∈ G, @Formula.Realize language _ (structureOn W.A Y) _
        (forcingFormula.{u} φ)
        (Fin.cons ⟨p.val,tr.mem_trans p.property c⟩
          (tuple ⟨_,c⟩ ⟨_,o⟩ ⟨_,ht⟩ v default)) := by
  have cut := generic_elementary P G tr c o elem hG t ht
  rw [val_rebase]
  refine (cut.choose_spec φ u).symm.trans ?_
  let V := inclusion elem.choose ∘ v
  have eq (i) : ((inclusion cut.choose ∘ u) i).val = val P G (V i).val :=
    (hu i).trans (val_rebase P tr c o G _)
  refine (truth P G t V default hG φ _ default eq (fun i => Fin.elim0 i)).trans ?_
  refine exists_congr fun p => and_congr_right fun _ => ?_
  let l := tuple (M := ↥Y) ⟨_,c⟩ ⟨_,o⟩ ⟨_,ht⟩ v (default : Fin 0 → ↥Y)
  have map : inclusion elem.choose ∘ l =
      tuple (M := ↥W.X) ⟨_,P.carrier_mem⟩ ⟨_,P.order_mem⟩ t V (default : Fin 0 → ↥W.X) := by
    funext i
    unfold l tuple
    simp only [Function.comp_apply]
    cases (Fintype.equivFin (Params m 0)).symm i with
    | inl j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => rw [Fin.eq_zero j]; rfl
    | inr j =>
      cases j with
      | inl => rfl
      | inr j => exact Fin.elim0 j
  have read := elem.choose_spec (forcingFormula.{u} φ)
    (Fin.cons ⟨p.val,tr.mem_trans p.property c⟩ l)
  rw [Fin.comp_cons,map] at read
  exact ((expressedFormula (express.{u} φ)).choose_spec W _ _ _ V default (cond P p)).symm.trans read

end IU.CardinalFoundation.Relative.Internal.Forcing
