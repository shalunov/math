import IU311InternalRealSections

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000

def pairDomain (M : Model.{u}) (i j : N M) :=
  plusSet M (M.singleton i.v) (M.singleton j.v)

theorem pairDomain_comm (i j : N M) : pairDomain M i j = pairDomain M j i :=
  M.ext _ _ fun _x => (plus_mem _ _ _ _).trans (or_comm.trans (plus_mem _ _ _ _).symm)

theorem pairDomain_split {i j : N M} (ij : i ≠ j) :
    Split M (pairDomain M i j) (M.singleton i.v) (M.singleton j.v) := by
  refine ⟨plus_mem _ _ _,fun x hi hj => ?_⟩
  exact ij (N.ext (((singleton_iff_value _ _ _).mp hi).symm.trans ((singleton_iff_value _ _ _).mp hj)))

theorem pairDomain_number (i j : N M) :
    ∃ f, Injects M (pairDomain M i j) f ∧
      ∀ x, M.mem x (pairDomain M i j) → M.mem (read M f x) M.omega := by
  obtain ⟨f,_,he⟩ := map_exists (pairDomain M i j) (V.root M)
  refine ⟨f,fun x y xh yh eq => ?_,fun x hx => ?_⟩
  · rwa [he x xh,he y yh] at eq
  · rw [he x hx]
    rcases (plus_mem _ _ _ _).mp hx with a | b
    · exact ((singleton_iff_value _ _ _).mp a).symm ▸ i.ok
    · exact ((singleton_iff_value _ _ _).mp b).symm ▸ j.ok

def testedPair (M : Model.{u}) (i j : N M) (P : Real M → Real M → Prop) (t : M.obj) :=
  P (view M (read M t i.v)) (view M (read M t j.v))

theorem testedPair_glue {i j : N M} (ij : i ≠ j) (P : Real M → Real M → Prop)
    (x y : M.obj) :
    testedPair M i j P (glue M (pairDomain M i j) (M.singleton i.v) x y) ↔
      P (view M (read M x i.v)) (view M (read M y j.v)) := by
  unfold testedPair
  rw [read_glue_left (pairDomain_split ij) x y _ ((singleton_iff_value M _ _).mpr rfl),
    read_glue_right (pairDomain_split ij) x y _ ((singleton_iff_value M _ _).mpr rfl)]

/-- Model-relative Kuratowski–Ulam on the same pair of internal real
coordinates, in the direction needed for testing a residual complement. -/
theorem pair_sections_forward (ad : AD M) {i j : N M} (ij : i ≠ j) {P : Real M → Real M → Prop}
    (h : Residual M (pairDomain M i j) M.empty (testedPair M i j P)) :
    RealResidual M (fun x => RealResidual M (P x)) := by
  obtain ⟨f,fi,fn⟩ := pairDomain_number i j
  let hh := pairDomain_split ij
  apply (single_residual_iff i.v).mpr
  apply (split_residual_sections ad hh fi fn h).mono
  intro x hx rr
  apply (single_residual_iff j.v).mpr
  exact (residual_tail_pull hh hx.1 rr).mono fun y _ h => (testedPair_glue ij P x y).mp h

/-- If every internal real section is residual, the original internally
definable pair predicate is residual. Both implications are on the
unchanged IU823FO model and actual two-coordinate board. -/
theorem pair_sections_reverse (ad : AD M) {i j : N M} (ij : i ≠ j) {P : Real M → Real M → Prop}
    (dP : D (base M) (testedPair M i j P)) (h : ∀ x, RealResidual M (P x)) :
    Residual M (pairDomain M i j) M.empty (testedPair M i j P) := by
  obtain ⟨f,fi,fn⟩ := pairDomain_number i j
  let hh := pairDomain_split ij
  apply split_fromSlices ad hh (small_one _) fi fn _ dP
  intro t ht
  let x := fixSlots M (M.singleton i.v) t
  have hx : ArrayOn M (M.singleton i.v) x := restrict_array hh.left ht
  have y := (single_residual_iff j.v).mp (h (view M (read M x i.v)))
  exact residual_tail_lift hh hx (y.mono fun z _ he => (testedPair_glue ij P x z).mpr he)

theorem RealResidual.and {P Q : Real M → Prop} (h : RealResidual M P) (k : RealResidual M Q) :
    RealResidual M (fun a => P a ∧ Q a) := by
  obtain ⟨B,hB,b⟩ := h
  obtain ⟨C,hC,c⟩ := k
  obtain ⟨S,sD,ss⟩ := joint_open_banks hB hC
  exact ⟨S,sD,fun a ha => ⟨b _ (ss a ha).1,c _ (ss a ha).2⟩⟩

theorem real_residual_true (M : Model.{u}) : RealResidual M (fun _ => True) := by
  obtain ⟨B,b⟩ := IU821FO.mark_set (fun (_ _ : N M) => True)
    ((D.no (base M)).neg.congr (fun _ => by simp))
  refine ⟨B,fun j w => ?_,fun _ _ => trivial⟩
  obtain ⟨a,ha⟩ := IU821FO.realize w
  exact ⟨a,ha,w,(b j w).mpr trivial,ha⟩

def avoidsPrefix (M : Model.{u}) (F j : M.obj) (a : Real M) :=
  ∀ i, M.mem i j → ¬ M.mem a.v (read M F i)

theorem avoidsPrefixDef {Γ : Type u} {A : Ctx M Γ} (F : M.obj) {j : Γ → M.obj} {a : Γ → Real M}
    (hj : V A j) (ha : RV A a) : D A (fun s => avoidsPrefix M F (j s) (a s)) := by
  unfold avoidsPrefix
  apply D.all
  exact ((V.last A).mem hj.up).imp ((ha.up.v.mem ((V.const F).rd (V.last A))).neg)

theorem prefixResidualDef (F : M.obj) :
    D (base M) (fun j => RealResidual M (avoidsPrefix M F j)) := by
  unfold RealResidual
  apply D.exR
  have hB := RV.view (V.last (base M))
  apply D.and (denseDef hB)
  apply IU821FO.allR
  apply D.imp (allOpenDef hB.up (RV.view (V.last _)))
  exact avoidsPrefixDef F (V.root M).up.up (RV.view (V.last _))

def separatedIndex (M : Model.{u}) (F J : M.obj) (a b : Real M) :=
  (¬ avoidsPrefix M F J a) → (¬ avoidsPrefix M F J b) →
    ∃ i, M.mem i J ∧ M.mem a.v (read M F i) ∧
      ∀ k, k = i ∨ M.mem k i → ¬ M.mem b.v (read M F k)

theorem separatedIndexDef {Γ : Type u} {A : Ctx M Γ} (F J : M.obj) {a b : Γ → Real M}
    (ha : RV A a) (hb : RV A b) : D A (fun s => separatedIndex M F J (a s) (b s)) := by
  unfold separatedIndex
  apply D.imp (avoidsPrefixDef F (V.const J) ha).neg
  apply D.imp (avoidsPrefixDef F (V.const J) hb).neg
  apply D.ex
  apply D.and ((V.last A).mem (V.const J))
  apply D.and (ha.up.v.mem ((V.const F).rd (V.last A)))
  apply D.all
  exact (((V.last A.up).eq (V.last A).up).or ((V.last A.up).mem (V.last A).up)).imp
    ((hb.up.up.v.mem ((V.const F).rd (V.last A.up))).neg)

theorem separate_sections (F J : M.obj) (small : ∀ i, M.mem i J →
    RealResidual M (avoidsPrefix M F i) ∧
      RealResidual M (fun a => ¬ M.mem a.v (read M F i))) (a : Real M) :
    RealResidual M (separatedIndex M F J a) := by
  by_cases e : avoidsPrefix M F J a
  · exact (real_residual_true M).mono fun _ _ h => (h e).elim
  · have ex : ∃ i, M.mem i J ∧ M.mem a.v (read M F i) :=
      Classical.byContradiction fun no => e (fun i hi hm => no ⟨i,hi,hm⟩)
    obtain ⟨i,hi,hm⟩ := ex
    exact ((small i hi).1.and (small i hi).2).mono fun _ h _ _ =>
      ⟨i,hi,hm,fun k hk => hk.elim (fun e' => e'.symm ▸ h.2) (h.1 k)⟩

theorem separate_both_imp (F J : M.obj)
    (cmp : ∀ i k, M.mem i J → M.mem k J → i = k ∨ M.mem i k ∨ M.mem k i)
    (a b : Real M) (l : separatedIndex M F J a b) (r : separatedIndex M F J b a)
    (na : ¬ avoidsPrefix M F J a) : avoidsPrefix M F J b := by
  apply Classical.byContradiction
  intro nb
  obtain ⟨i,hi,ai,blow⟩ := l na nb
  obtain ⟨k,hk,bk,alow⟩ := r nb na
  rcases cmp i k hi hk with e | e | e
  · exact alow i (.inl e) ai
  · exact alow i (.inr e) ai
  · exact blow k (.inr e) bk

theorem no_bad_prefix (ad : AD M) (F J : M.obj)
    (cmp : ∀ i k, M.mem i J → M.mem k J → i = k ∨ M.mem i k ∨ M.mem k i)
    (small : ∀ i, M.mem i J → RealResidual M (avoidsPrefix M F i) ∧
      RealResidual M (fun a => ¬ M.mem a.v (read M F i))) :
    RealResidual M (avoidsPrefix M F J) := by
  let i : N M := 0
  let j : N M := 1
  have ne : i ≠ j := Ne.symm (sn 0)
  have la : D (base M) (testedPair M i j (separatedIndex M F J)) := by
    unfold testedPair
    apply separatedIndexDef F J (RV.view _) (RV.view _) <;> obj311
  have ra : D (base M) (testedPair M j i (separatedIndex M F J)) := by
    unfold testedPair
    apply separatedIndexDef F J (RV.view _) (RV.view _) <;> obj311
  have l := pair_sections_reverse ad ne la (separate_sections F J small)
  have r := pair_sections_reverse ad ne.symm ra (separate_sections F J small)
  rw [pairDomain_comm j i] at r
  let P (a b : Real M) := (¬ avoidsPrefix M F J a) → avoidsPrefix M F J b
  have h : Residual M (pairDomain M i j) M.empty (testedPair M i j P) :=
    (l.and r).mono fun _ _ both => separate_both_imp F J cmp _ _ both.1 both.2
  have hh := pair_sections_forward ad ne h
  apply Classical.byContradiction
  intro notRes
  exact notRes (hh.mono fun _ v => Classical.byContradiction fun na => notRes (v.mono fun _ k => k na))

theorem in_succ_ordinal (M : Model.{u}) (I x : M.obj) :
    M.mem x (M.succ I) ↔ M.mem x I ∨ x = I := by
  change M.mem x (adjoin M I I) ↔ _
  exact adjoin_iff _ _ _

/-- The full well-ordered category-union theorem on actual internal
reals, in every IU823FO model of ZF+AD, including nonstandard omega.
No simultaneous family of witnesses for the ordinal is selected. -/
theorem real_wellordered_union (ad : AD M) (F I : M.obj) (oi : M.Ordinal I)
    (rows : ∀ i, M.mem i I → RealResidual M (fun a => ¬ M.mem a.v (read M F i))) :
    RealResidual M (avoidsPrefix M F I) := by
  apply Classical.byContradiction
  intro notRes
  obtain ⟨E,he⟩ := sep (M.succ I) (prefixResidualDef F).neg
  have eo : E ≠ M.empty := fun e =>
    M.empty_spec I (e ▸ (he I).mpr ⟨(in_succ_ordinal M I I).mpr (.inr rfl),notRes⟩)
  obtain ⟨J,hJ,first⟩ := M.foundation E eo
  have prop := (he J).mp hJ
  have sub : M.sub J I := by
    rcases (in_succ_ordinal M I J).mp prop.1 with j | e
    · exact oi.1 _ j
    · subst J; exact fun _ h => h
  have small (i : M.obj) (ik : M.mem i J) : RealResidual M (avoidsPrefix M F i) := by
    apply Classical.byContradiction
    intro bad
    exact first i ik ((he i).mpr ⟨(in_succ_ordinal M I i).mpr (.inl (sub i ik)),bad⟩)
  exact prop.2 (no_bad_prefix ad F J (fun i k hi hk => oi.2.2 i k (sub _ hi) (sub _ hk))
    (fun i hi => ⟨small i hi,rows _ (sub _ hi)⟩))

theorem dChartMemberImage {d u c : M.obj} {Γ : Type u} {A : Ctx M Γ} {r W : Γ → M.obj}
    (hr : V A r) (hV : V A W) :
    D A (fun t => ∃ x, Fits M d u x ∧ read M c x = r t ∧ M.mem x (W t)) := by
  apply D.ex
  exact (dFits (V.const _) (V.const _) (V.last A)).and
    ((((V.const c).rd (V.last A)).eq hr.up).and ((V.last A).mem hV.up))

/-- Full well-ordered meager additivity on the literal internally
numbered marked boards, and not just on their real coding. -/
theorem marked_wellordered_union_of_AD {d u f : M.obj} (ad : AD M)
    (hm : Mark M d u) (fi : Injects M d f)
    (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (F I : M.obj) (oi : M.Ordinal I)
    (rows : ∀ i, M.mem i I → Residual M d u (fun x => ¬ M.mem x (read M F i))) :
    Residual M d u (fun x => ∀ i, M.mem i I → ¬ M.mem x (read M F i)) := by
  by_cases ex : ∃ j, Free M d u j
  · obtain ⟨j,hj⟩ := ex
    obtain ⟨_,h⟩ := indices hj fi toN
    obtain ⟨c,hc⟩ := chart_exists h hm
    let T (i : M.obj) := cut M (Cantor M) (fun r =>
      ∃ x, Fits M d u x ∧ read M c x = r ∧ M.mem x (read M F i))
    have vt : V (base M) T := by
      unfold T
      apply vCut (V.const _)
      exact dChartMemberImage (V.last _) (((V.const F).rd (V.root M)).up)
    obtain ⟨S,_,hs⟩ := map_exists I vt
    have eq (i) (hi : M.mem i I) (x) (hx : Fits M d u x) :
        M.mem (view M (read M c x)).v (read M S i) ↔ M.mem x (read M F i) := by
      obtain ⟨a,ha⟩ := (real_iff _ _).mp (hc.valid x hx)
      rw [hs i hi,ha,view_eq]
      change M.mem a.v (cut M (Cantor M)
        (fun r => ∃ y, Fits M d u y ∧ read M c y = r ∧ M.mem y (read M F i))) ↔ _
      rw [mem_cut _ (dChartMemberImage (V.root M) (V.const (read M F i))),
        and_iff_right ((real_iff _ _).mpr ⟨a,rfl⟩)]
      constructor
      · rintro ⟨y,hy,ey,hm⟩
        obtain rfl := hc.inject x y hx hy (ha.trans ey.symm)
        exact hm
      · exact fun hr => ⟨x,hx,ha,hr⟩
    have rr (i) (hi : M.mem i I) : RealResidual M (fun a => ¬ M.mem a.v (read M S i)) :=
      real_residual_of_chart hc ((rows i hi).mono fun x hx h => fun e => h ((eq i hi x hx).mp e))
    exact (chart_residual_of_real hc (real_wellordered_union ad S I oi rr)).mono
      (fun x hx h i hi e => h i hi ((eq i hi x hx).mpr e))
  · obtain ⟨x,hx,unique⟩ := only_marked_board hm ex
    apply plain
    intro y hy i hi
    obtain ⟨G,gG,g⟩ := rows i hi
    have gPass (j : N M) : M.mem x (read M G j.v) := by
      obtain ⟨z,hz,_,e⟩ := (gG.2 j).2 x hx M.empty (small_empty M) (empty_sub _) 0
      exact (unique z hz).symm ▸ e
    exact unique y hy ▸ g x hx gPass

theorem internal_Unite {d f I : M.obj} (ad : AD M) (fi : Injects M d f)
    (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega) : Unite M d I := by
  intro oi F _ rows
  exact marked_wellordered_union_of_AD ad (empty_mark M d) fi toN F I oi rows

end IU311Internal

#print axioms IU311Internal.real_wellordered_union
#print axioms IU311Internal.marked_wellordered_union_of_AD
#print axioms IU311Internal.internal_Unite
