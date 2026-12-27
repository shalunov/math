import IU4101DualSuccessorPlacement

open IU16410 IU823FO IU4101ADRecoding IU4101DenseMixed
open IU4101FirstSuccessorRestriction IU4101FirstSuccessorPlacement
open IU4101LookupBank IU4101LookupSeparation IU4101DualSuccessorPlacement Classical
noncomputable section
namespace IU4101RankLabelledDemands
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 67000000
set_option maxRecDepth 16000

def Code (f : Fn M) := ∀ {Γ : Type u} {A : Ctx M Γ} {q : Γ → N M}, Num A q → Num A (fun x => f (q x))

theorem tab_congr_inside {n : N M} {f g : Fn M} (df : Code f) (dg : Code g) (h : ∀ i : N M, i < n → f i = g i)
    : tab n f = tab n g := by
  apply congrArg (cp n)
  let Q (k : N M) := (∀ i : N M, i < k → f i = g i) → stack f k = stack g k
  have dc : IU823FO.D (base M) (fun x => Q (asN M x)) := by
    let v := Num.norm (V.root M)
    let i := Num.norm (V.last (base M))
    have vv : IU823FO.D (base M) (fun x => ∀ i : N M, i < asN M x → f i = g i) := by
      apply IU823FO.D.allN
      exact (i.lt v.up).imp ((df i).eq (dg i))
    let a := (v.tab (show FnV (base M) (fun _ => f) from df (Num.norm (V.last (base M))))).hi
    let b := (v.tab (show FnV (base M) (fun _ => g) from dg (Num.norm (V.last (base M))))).hi
    have e := a.eq b
    exact vv.imp (by simpa only [tab,hi_cp] using e)
  have sf : Step (fun i w => cp (f i) w) := fun i w => (df i).cp w
  have sg : Step (fun i w => cp (g i) w) := fun i w => (dg i).cp w
  apply IU823FO.D.ind (r:=Q) dc _ _ n h
  · intro _
    unfold stack
    rw [iter_zero _ sf,iter_zero _ sg]
  · intro i ih hs
    unfold Q at ih
    unfold stack at ih ⊢
    rw [iter_succ _ sf,iter_succ _ sg,hs i (next i),ih (fun j h => hs j (IU823FO.trans h (next i)))]

theorem eval_fields (N₀ a b c d e : N M) :
    index N₀ (fieldWord a b c d e) =
      fieldWord (field N₀ a) (field N₀ b) (field N₀ c) (field N₀ d) (field N₀ e) := by
  unfold index
  rw [show lo (fieldWord a b c d e) = fieldCount M from lo_tab _ _]
  apply tab_congr_inside
  · intro Γ A q dq
    exact field_code (Num.const N₀) ((Num.const (fieldWord a b c d e)).look dq)
  · intro Γ A q z
    unfold fields
    exact Num.cond (z.eq (Num.const 0)) (Num.const (field N₀ a))
      (Num.cond (z.eq (Num.const 1)) (Num.const (field N₀ b))
        (Num.cond (z.eq (Num.const (S 1))) (Num.const (field N₀ c))
          (Num.cond (z.eq (Num.const (S (S 1)))) (Num.const (field N₀ d)) (Num.const (field N₀ e)))))
  · intro j h
    rw [field_read a b c d e h]
    unfold fields
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> rfl

/-- Same literal field order for both incidence directions. The
    two possible variable integer positions remain visible. -/
def edgeWord (rank label restricted : N M) :=
  fieldWord rank (lo label) (hi label) (lo restricted) (hi restricted)
def below (rank label restrictionBody : N M) :=
  fieldWord (constField rank) (constField (lo label)) (constField (hi label))
    (variableField 0) (constField restrictionBody)
def above (rank labelBody restricted : N M) :=
  fieldWord (constField rank) (variableField 0) (constField labelBody)
    (constField (lo restricted)) (constField (hi restricted))

theorem below_code {r l a : Γ → N M} (r' : Num A r) (l' : Num A l) (a' : Num A a) :
    Num A (fun p => below (r p) (l p) (a p)) :=
  field_word_code ((Num.const 0).cp r') ((Num.const 0).cp l'.lo) ((Num.const 0).cp l'.hi)
    (Num.const (variableField 0)) ((Num.const 0).cp a')

theorem above_code {r l a : Γ → N M} (r' : Num A r) (l' : Num A l) (a' : Num A a) :
    Num A (fun p => above (r p) (l p) (a p)) :=
  field_word_code ((Num.const 0).cp r') (Num.const (variableField 0)) ((Num.const 0).cp l')
    ((Num.const 0).cp a'.lo) ((Num.const 0).cp a'.hi)

private theorem succ_eq (a b : N M) : S a = S b ↔ a = b := ⟨injS,congrArg S⟩
private theorem zero_ne_succ (a : N M) : (0 : N M) ≠ S a := (sn a).symm
private theorem one_eq (M : Model.{u}) : (1 : N M) = S 0 := rfl
private theorem plus_right_zero (a : N M) : plus a 0 = a := iter_zero a (fun _ b => b.s)
attribute [local simp] sn succ_eq zero_ne_succ one_eq

theorem eval_below (N₀ rank l d : N M) :
    index N₀ (below rank l d) = edgeWord rank l (cp N₀ d) := by
  unfold below edgeWord
  rw [eval_fields]
  simp [field,constField,variableField,lo_cp,hi_cp]

theorem eval_above (N₀ rank l d : N M) :
    index N₀ (above rank l d) = edgeWord rank (cp N₀ l) d := by
  unfold above edgeWord
  rw [eval_fields]
  simp [field,constField,variableField,lo_cp,hi_cp]

theorem valid_indices (M : Model.{u}) :
    (0 : N M) < fieldCount M ∧ (1 : N M) < fieldCount M ∧ S (1 : N M) < fieldCount M ∧
      S (S (1 : N M)) < fieldCount M ∧ S (S (S (1 : N M))) < fieldCount M := by
  obtain ⟨a,b,c,d⟩ := stages M
  exact ⟨IU823FO.trans (next 0) (IU823FO.trans a (IU823FO.trans b (IU823FO.trans c d))),
    IU823FO.trans a (IU823FO.trans b (IU823FO.trans c d)),IU823FO.trans b (IU823FO.trans c d),
      IU823FO.trans c d,d⟩

theorem below_variable (r l b : N M) : Variable (below r l b) := by
  have h := (valid_indices M).2.2.2.1
  refine ⟨S (S 1),by simpa only [below,lo_tab,fieldWord] using h,?_⟩
  unfold below
  rw [field_read _ _ _ _ _ h]
  simp [fields,variableField,lo_cp]

theorem above_variable (r l b : N M) : Variable (above r l b) := by
  have h := (valid_indices M).2.1
  refine ⟨1,by simpa only [above,lo_tab,fieldWord] using h,?_⟩
  unfold above
  rw [field_read _ _ _ _ _ h]
  simp [fields,variableField,lo_cp]

theorem own_rank_below (r l b : N M) : look (below r l b) 0 = constField r := by
  unfold below
  rw [field_read _ _ _ _ _ (valid_indices M).1]
  simp [fields]

theorem own_rank_above (r l b : N M) : look (above r l b) 0 = constField r := by
  unfold above
  rw [field_read _ _ _ _ _ (valid_indices M).1]
  simp [fields]

theorem cross_rank {r s : N M} (rs : r ≠ s) (l b l' b' : N M) :
    DistinctWords (below r l b) (above s l' b') := by
  have h := (valid_indices M).1
  apply rank_field_separates
  · simpa only [below,fieldWord,lo_tab] using h
  · simpa only [above,fieldWord,lo_tab] using h
  · rw [own_rank_below,constField,lo_cp]
  · rw [own_rank_above,constField,lo_cp]
  · simpa only [own_rank_below,own_rank_above,constField,hi_cp] using rs

theorem below_same_rank {r l l' b b' : N M} (different : l ≠ l' ∨ b ≠ b') :
    DistinctWords (below r l b) (below r l' b') := by
  have vb := valid_indices M
  have split : lo l ≠ lo l' ∨ hi l ≠ hi l' ∨ b ≠ b' := by
    rcases different with e|e
    · by_cases h : lo l = lo l'
      · exact .inr (.inl (fun k => e ((pair_split l).symm.trans ((by rw [h,k] : cp (lo l) (hi l) = cp (lo l') (hi l')).trans (pair_split l')))))
      · exact .inl h
    · exact .inr (.inr e)
  rcases split with h|h|h
  · have k := vb.2.1
    apply visible_offset_separates (i:=1)
    · simpa only [below,fieldWord,lo_tab] using k
    · simpa only [below,fieldWord,lo_tab] using k
    · unfold below
      rw [field_read _ _ _ _ _ k,field_read _ _ _ _ _ k]
      simpa [fields,constField,hi_cp] using h
  · have k := vb.2.2.1
    apply visible_offset_separates (i:=S 1)
    · simpa only [below,fieldWord,lo_tab] using k
    · simpa only [below,fieldWord,lo_tab] using k
    · unfold below
      rw [field_read _ _ _ _ _ k,field_read _ _ _ _ _ k]
      simpa [fields,constField,hi_cp] using h
  · have k := vb.2.2.2.2
    apply visible_offset_separates (i:=S (S (S 1)))
    · simpa only [below,fieldWord,lo_tab] using k
    · simpa only [below,fieldWord,lo_tab] using k
    · unfold below
      rw [field_read _ _ _ _ _ k,field_read _ _ _ _ _ k]
      simpa [fields,constField,hi_cp] using h

theorem above_same_rank {r l l' b b' : N M} (different : l ≠ l' ∨ b ≠ b') :
    DistinctWords (above r l b) (above r l' b') := by
  have vb := valid_indices M
  have split : l ≠ l' ∨ lo b ≠ lo b' ∨ hi b ≠ hi b' := by
    rcases different with e|e
    · exact .inl e
    · by_cases h : lo b = lo b'
      · exact .inr (.inr (fun k => e ((pair_split b).symm.trans ((by rw [h,k] : cp (lo b) (hi b) = cp (lo b') (hi b')).trans (pair_split b')))))
      · exact .inr (.inl h)
  rcases split with h|h|h
  · have k := vb.2.2.1
    apply visible_offset_separates (i:=S 1)
    · simpa only [above,fieldWord,lo_tab] using k
    · simpa only [above,fieldWord,lo_tab] using k
    · unfold above
      rw [field_read _ _ _ _ _ k,field_read _ _ _ _ _ k]
      simpa [fields,constField,hi_cp] using h
  · have k := vb.2.2.2.1
    apply visible_offset_separates (i:=S (S 1))
    · simpa only [above,fieldWord,lo_tab] using k
    · simpa only [above,fieldWord,lo_tab] using k
    · unfold above
      rw [field_read _ _ _ _ _ k,field_read _ _ _ _ _ k]
      simpa [fields,constField,hi_cp] using h
  · have k := vb.2.2.2.2
    apply visible_offset_separates (i:=S (S (S 1)))
    · simpa only [above,fieldWord,lo_tab] using k
    · simpa only [above,fieldWord,lo_tab] using k
    · unfold above
      rw [field_read _ _ _ _ _ k,field_read _ _ _ _ _ k]
      simpa [fields,constField,hi_cp] using h


/- An actual finite request may mix both incidence directions. A lower
   row carries (old label, exact variable-free restriction body); an
   upper row carries (new label body, exact old whole restriction). -/
def side (z : N M) := lo z
def observed (z : N M) := lo (hi z)
def expected (z : N M) := IU823FO.bool (hi (hi z))

def template (r s z : N M) :=
  if side z = 0 then below r (lo (observed z)) (hi (observed z))
  else above s (lo (observed z)) (hi (observed z))

theorem template_code {r s z : Γ → N M} (dr : Num A r) (ds : Num A s) (dz : Num A z) :
    Num A (fun p => template (r p) (s p) (z p)) :=
  Num.cond (dz.lo.eq (Num.const 0)) (below_code dr dz.hi.lo.lo dz.hi.lo.hi)
    (above_code ds dz.hi.lo.lo dz.hi.lo.hi)

def actualEdge (N₀ r s z : N M) :=
  if side z = 0 then edgeWord r (lo (observed z)) (cp N₀ (hi (observed z)))
  else edgeWord s (cp N₀ (lo (observed z))) (hi (observed z))

theorem evaluated_template (N₀ r s z : N M) :
    index N₀ (template r s z) = actualEdge N₀ r s z := by
  by_cases h : side z = 0 <;> simp [template,actualEdge,h,eval_below,eval_above]

def demands (r s w : N M) :=
  tab (lo w) (fun j => cp (template r s (look w j)) (hi (hi (look w j))))

theorem demands_code {r s w : Γ → N M} (dr : Num A r) (ds : Num A s) (dw : Num A w) :
    Num A (fun x => demands (r x) (s x) (w x)) :=
  let z := dw.up.look (Num.norm (V.last A))
  dw.lo.tab ((template_code dr.up ds.up z).cp z.hi.hi)

theorem demands_read {r s w j : N M} (h : j < lo w) :
    look (demands r s w) j = cp (template r s (look w j)) (hi (hi (look w j))) :=
  let z := (Num.const w).look (Num.norm (V.root M))
  look_tab (a:=fun j => cp (template r s (look w j)) (hi (hi (look w j))))
    (graph_exists ((template_code (Num.const r) (Num.const s) z).cp z.hi.hi)) h

def Separated (w : N M) :=
  ∀ i j : N M, i < lo w → j < lo w → i ≠ j →
    (side (look w i) = 0 ↔ side (look w j) = 0) → observed (look w i) ≠ observed (look w j)

theorem wordView_sep {u v : N M} (ne : u ≠ v) : lo u ≠ lo v ∨ hi u ≠ hi v := by
  by_cases l : lo u = lo v
  · refine .inr (fun h => ne ?_)
    calc
      u = cp (lo u) (hi u) := (pair_split u).symm
      _ = cp (lo v) (hi v) := by rw [l,h]
      _ = v := pair_split v
  · exact .inl l

theorem words_ne_symm {u v : N M} : DistinctWords u v → DistinctWords v u := by
  rintro (h|⟨i,a,b,e⟩)
  · exact .inl (Ne.symm h)
  · exact .inr ⟨i,b,a,Ne.symm e⟩

theorem actual_demands_distinct {r s w : N M} (rs : r ≠ s) (ds : Separated w) :
    (∀ i : N M, i < lo (demands r s w) → Variable (pattern (demands r s w) i)) ∧
    (∀ i j : N M, i < lo (demands r s w) → j < lo (demands r s w) → i ≠ j →
      DistinctWords (pattern (demands r s w) i) (pattern (demands r s w) j)) := by
  have l : lo (demands r s w) = lo w := lo_tab _ _
  constructor
  · intro i h
    rw [pattern,demands_read (l ▸ h),lo_cp,template]
    by_cases s : side (look w i) = 0
    · rw [show (if side (look w i) = 0 then _ else _) =
        below r (lo (observed (look w i))) (hi (observed (look w i))) from ite_eq_left s]
      exact below_variable _ _ _
    · rw [show (if side (look w i) = 0 then _ else _) =
        above _ (lo (observed (look w i))) (hi (observed (look w i))) from ite_eq_right s]
      exact above_variable _ _ _
  · intro i j hI hJ neq
    rw [pattern,demands_read (l ▸ hI),lo_cp,pattern,demands_read (l ▸ hJ),lo_cp]
    by_cases a : side (look w i) = 0
    · by_cases b : side (look w j) = 0
      · have diff := wordView_sep (ds i j (l ▸ hI) (l ▸ hJ) neq ⟨fun _ => b,fun _ => a⟩)
        simpa only [template,a,b,↓reduceIte] using below_same_rank (r:=r) diff
      · simpa only [template,a,b,↓reduceIte] using cross_rank rs
          (lo (observed (look w i))) (hi (observed (look w i))) (lo (observed (look w j))) (hi (observed (look w j)))
    · by_cases b : side (look w j) = 0
      · apply words_ne_symm
        simpa only [template,a,b,↓reduceIte] using cross_rank rs
          (lo (observed (look w j))) (hi (observed (look w j))) (lo (observed (look w i))) (hi (observed (look w i)))
      · have diff := wordView_sep (ds i j (l ▸ hI) (l ▸ hJ) neq ⟨fun g => (a g).elim,fun g => (b g).elim⟩)
        simpa only [template,a,b,↓reduceIte] using above_same_rank (r:=s) diff

/-- An actual single internally coded shared table serves both
    rank-labelled incidence groups. The movable integer is the
    literal rendered restriction scalar in the lower group and
    the literal label scalar in the upper group, not a surrogate
    fresh identifier. Every genuine finite mixed request works
    in any prescribed bottom part and beyond any bound. -/
theorem common_rank_labelled_lookup (M : Model.{u}) :
    ∃ T : Real M, UniformLookup T ∧
      ∀ r s w part bound : N M, r ≠ s → Separated w →
        ∃ actual : N M, lo actual = part ∧ bound < actual ∧
          ∀ i : N M, i < lo w → bit T (actualEdge actual r s (look w i)) = expected (look w i) := by
  obtain ⟨T,own⟩ := shared_lookup_exists M
  refine ⟨T,own,fun r s w part b rs sep => ?_⟩
  have q := actual_demands_distinct rs sep
  obtain ⟨a,h₁,h₂,rd⟩ := own (demands r s w) part b q.1 q.2
  refine ⟨a,h₁,h₂,fun i hi => ?_⟩
  have h : i < lo (demands r s w) := (show lo (demands r s w) = lo w from lo_tab _ _).symm ▸ hi
  have z := rd i h
  rwa [address,pattern,desired,demands_read hi,lo_cp,hi_cp,evaluated_template] at z

end IU4101RankLabelledDemands
