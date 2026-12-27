import IU225FiniteCert

open IU16410 IU823FO Classical
open IU823FO.Machine IU225.PackedProgram IU225.FiniteCert
noncomputable section
namespace IU225.FiniteCert
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4800

private theorem one : (1 : N M) = S 0 := rfl
private theorem seqv {a b : N M} : S a = S b ↔ a = b :=
  ⟨injS,congrArg S⟩
private theorem zs (a : N M) : (0 : N M) ≠ S a := Ne.symm (sn a)

theorem cell_num {Γ : Type u} {A : Ctx M Γ} {w j i : Γ → N M}
    (hw : Num A w) (hj : Num A j) (hᵢ : Num A i) :
    Num A (fun a => cell (w a) (j a) (i a)) := by
  unfold cell
  exact Num.cond ((hj.cp hᵢ).lt hw.lo) (Num.look hw (hj.cp hᵢ)) (Num.const 0)

theorem known_d {Γ : Type u} {A : Ctx M Γ} {w j i y : Γ → N M}
    (hw : Num A w) (hj : Num A j) (hᵢ : Num A i) (hy : Num A y) :
    D A (fun a => Known (w a) (j a) (i a) (y a)) :=
  (cell_num hw hj hᵢ).lo.eq hy.s

theorem valid_at {o : Fn M} {c w k i y : N M}
    (h : Valid o c w) (v : Known w k i y) :
    k < lengthOf c ∧ ∃ t, Rule o (instruction c k) w k i y t := by
  have a : cp k i < lo w := by
    apply Classical.byContradiction
    intro q
    have e : lo (0 : N M) = S y := by simpa only [Known,cell,ite_eq_right q] using v
    rw [lo_zero] at e
    exact zs _ e
  have e : cell w k i = look w (cp k i) := ite_eq_left a
  have q := h (cp k i) a (by rw [← e,v]; exact sn _)
  rw [lo_cp,hi_cp,← e] at q
  have t : pred (lo (cell w k i)) = y := known_value_eq v
  rw [t] at q
  exact ⟨q.1,_,q.2⟩

/-- Two finite derivation tables cannot disagree at any common certified
cell. This does not assume totality on the oracle, even on one input. -/
private theorem rule_unique {o : Fn M} {r w v k i a b s t : N M}
    (u : Rule o r w k i a s) (z : Rule o r v k i b t)
    (prior : ∀ j, j < k → ∀ m y y', Known w j m y → Known v j m y' → y = y') :
    a = b := by
  have sameVal {j m : N M} (hj : j < k) (h : Ready w j m) (h' : Ready v j m) :
      value w j m = value v j m := prior j hj m _ _ (known_value h) (known_value h')
  rcases u with ⟨tag,_,va⟩|⟨tag,_,va⟩|⟨tag,va⟩|
    ⟨tag,ear,ra,va⟩|⟨tag,ear,ra,va⟩|⟨tag,ear,ra,va⟩|
    ⟨tag,ear,az,amin⟩|⟨tag,ej,el,hl,aj⟩|⟨tag,ej,el,hj,hl,va⟩|
    ⟨tag,ej,el,_,aj,va,asuc⟩|⟨tag,ej,el,em,hj,hl,hm,va⟩ <;>
    simp only [Rule,tag,one,seqv,zs,sn,eq_self,true_and,false_and,
      or_false,false_or] at z
  · exact va.trans z.2.symm
  · exact va.trans z.2.symm
  · exact va.symm.trans z
  · exact va.trans ((congrArg S (sameVal ear ra z.2.1)).trans z.2.2.symm)
  · exact va.trans ((congrArg lo (sameVal ear ra z.2.1)).trans z.2.2.symm)
  · exact va.trans ((congrArg hi (sameVal ear ra z.2.1)).trans z.2.2.symm)
  · obtain ⟨_,bz,bmin⟩ := z
    refine anti ((total a b).resolve_right ?_) ((total b a).resolve_right ?_)
    · intro h
      obtain ⟨v1,nz⟩ := amin b h
      exact nz (prior _ ear _ _ _ (known_value v1) bz)
    · intro h
      obtain ⟨v1,nz⟩ := bmin a h
      exact nz ((prior _ ear _ _ _ az (known_value v1)).symm)
  · obtain ⟨_,_,hr,bj⟩ := z
    rw [← sameVal el hl hr] at bj
    exact prior _ ej _ _ _ aj bj
  · obtain ⟨_,_,hr,lr,vb⟩ := z
    rw [va,vb,sameVal ej hj hr,sameVal el hl lr]
  · obtain ⟨_,_,_,bj,vb,bsuc⟩ := z
    have same (n : N M) : n ≤ hi i → look s n = look t n := by
      apply D.ind (r := fun n => n ≤ hi i → look s n = look t n) _ _ _ n
      · repeat' first | with_reducible apply Num.look | fo4
      · exact fun _ => prior _ ej _ _ _ aj bj
      · intro n ih hn
        have hn' := Sle.mp hn
        have e := ih (Or.inr hn')
        have q := asuc n hn'
        rw [e] at q
        exact prior _ el _ _ _ q (bsuc n hn')
    exact va.trans ((same _ (IU823FO.refl _)).trans vb.symm)
  · obtain ⟨_,_,_,jr,lr,mr,vb⟩ := z
    rw [va,vb,sameVal ej hj jr,sameVal el hl lr,sameVal em hm mr]

theorem valid_outputs_unique {o : Fn M} {c w v j i a b : N M}
    (h : Valid o c w) (u : Valid o c v) (ha : Known w j i a) (hb : Known v j i b) :
    a = b := by
  suffices ∀ k : N M, ∀ j, j < k → ∀ i a b, Known w j i a → Known v j i b → a = b
    from this (S j) j (next j) i a b ha hb
  intro k
  apply D.ind
    (r := fun k => ∀ j, j < k → ∀ i a b, Known w j i a → Known v j i b → a = b)
    _ _ _ k
  · repeat' first | with_reducible apply known_d | fo4
  · exact fun j hj => (lt0 j hj).elim
  · intro k ih j hj i a b ha hb
    rcases ltS.mp hj with rfl|hj
    · obtain ⟨_,s,hs⟩ := valid_at h ha
      obtain ⟨_,t,ht⟩ := valid_at u hb
      exact rule_unique hs ht ih
    · exact ih j hj i a b ha hb

theorem checks_unique {o : Fn M} {c i a b w v : N M}
    (h : Checks o c i a w) (u : Checks o c i b v) : a = b :=
  valid_outputs_unique h.2.2 u.2.2 h.2.1 u.2.1


private theorem rule_sound {o : Fn M} {F : M.obj} {r w k i y t : N M} {f : Fn M}
    (actual : Row o F k r f) (checked : Rule o r w k i y t)
    (prior : ∀ j, j < k → ∀ m v, Known w j m v → entry M F j m = v) :
    f i = y := by
  have val_matches {j i : N M} (hj : j < k) (hr : Ready w j i) :
      entry M F j i = value w j i := prior j hj _ _ (known_value hr)
  rcases actual with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨a,rfl,rfl⟩|
    ⟨j,hj,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,min⟩⟩|
    ⟨j,l,hj,hl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|
    ⟨j,l,m,hj,hl,hm,rfl,rfl⟩ <;>
    simp only [Rule,lo_cp,hi_cp,one,seqv,zs,sn,eq_self,true_and,false_and,
      or_false,false_or] at checked
  · exact checked.symm
  · exact checked.symm
  · exact checked
  · exact (congrArg S (val_matches hj checked.2.1)).trans checked.2.2.symm
  · exact (congrArg lo (val_matches hj checked.2.1)).trans checked.2.2.symm
  · exact (congrArg hi (val_matches hj checked.2.1)).trans checked.2.2.symm
  · obtain ⟨_,here,earlier⟩ := checked
    apply Smallest.eq (P := fun v => entry M F j (cp i v) = 0) (min i)
    refine ⟨prior j hj _ _ here,fun q hq eq => ?_⟩
    obtain ⟨yes,no⟩ := earlier q hq
    exact no ((val_matches hj yes).symm.trans eq)
  · obtain ⟨_,_,ready,r⟩ := checked
    change entry M F j (entry M F l i) = y
    rw [val_matches hl ready]
    exact prior j hj _ _ r
  · obtain ⟨_,_,ej,el,r⟩ := checked
    change cp (entry M F j i) (entry M F l i) = y
    rw [val_matches hj ej,val_matches hl el]
    exact r.symm
  · obtain ⟨_,_,_,start,final,steps⟩ := checked
    obtain ⟨run,graph⟩ := graph_exists (M:=M) (t := look t)
      (Num.look (Num.const t) (Num.norm (V.root M)))
    have hrun : Trace (entry M F j (lo i))
      (fun a b => entry M F l (cp (lo i) (cp a b))) (hi i) run := by
      refine ⟨(graph.val_eq _).trans (prior j hj _ _ start).symm,fun b hb => ?_⟩
      rw [graph.val_eq,graph.val_eq]
      exact (prior l hl _ _ (steps _ hb)).symm
    exact hrun.unique.trans ((graph.val_eq _).trans final.symm)
  · obtain ⟨_,_,_,e1,e2,e3,e⟩ := checked
    change (if entry M F j i = 0 then entry M F l i else entry M F m i) = y
    rw [val_matches hj e1,val_matches hl e2,val_matches hm e3]
    exact e.symm

/-- The certificate has the same readout as every exact original
whole-function execution of this packed program. -/
theorem valid_agrees_execution {o : Fn M} {P F : M.obj} {n k w j i y : N M}
    (h : Execution o n P F)
    (v : Valid o (cp n (cp k (IU863.pack M P n))) w)
    (haveCell : Known w j i y) : entry M F j i = y := by
  suffices ∀ k : N M, ∀ j, j < k → ∀ i y, Known w j i y → entry M F j i = y
    from this (S j) j (next j) i y haveCell
  intro a
  apply D.ind
    (r := fun k => ∀ j, j < k → ∀ i y, Known w j i y → entry M F j i = y)
    _ _ _ a
  · unfold entry
    repeat' first | with_reducible apply known_d | fo4
  · exact fun j hj => (lt0 j hj).elim
  · intro k ih j hj i y haveCell
    rcases ltS.mp hj with rfl|hj
    · obtain ⟨s,t,hscope⟩ := valid_at v haveCell
      have hn : j < n := by simpa only [lengthOf,lo_cp] using s
      rw [instruction_code P hn] at hscope
      exact rule_sound (h j hn).2 hscope ih
    · exact ih j hj i y haveCell

theorem checks_agrees_result {o : Fn M} {c i y w z : N M}
    (h : Checks o c i y w) (r : IU863.Result o c i z) : z = y := by
  obtain ⟨n,k,P,F,rfl,_,_,ex,rfl⟩ := r
  have q : Known w k i y := by simpa only [outputOf,hi_cp,lo_cp] using h.2.1
  exact valid_agrees_execution ex h.2.2 q

/-- Independently of any full execution, validation queries the real
only below the finite length of the certificate itself. -/
theorem hi_le_input (i : N M) : hi i ≤ i := by
  have h := (pick_iff (0 : N M) (fun b => ∃ a, cp a b = i) (hi i)).mp rfl
  rcases h with ⟨⟨a,e⟩,_⟩|⟨e,_⟩
  · calc
      hi i ≤ cp a (hi i) := cpR _ _
      _ = i := e
  · rw [e]; exact zle _

theorem checks_prefix {o o' : Fn M} {c i y w : N M}
    (agree : ∀ j, j < lo w → o j = o' j) (h : Checks o c i y w) :
    Checks o' c i y w := by
  refine ⟨h.1,h.2.1,fun q hq hh => ?_⟩
  obtain ⟨bounds,v⟩ := h.2.2 q hq hh
  refine ⟨bounds,?_⟩
  have eq := agree (hi q) (llt (hi_le_input q) hq)
  unfold Rule at *
  rwa [← eq]


/-- A nonvacuity check for the three nullary opcodes. Arbitrary internal
inputs, including nonstandard inputs, have actual accepted certificates. -/
theorem one_slot_certificate (o : Fn M) (r i y : N M)
    (h : (lo r = 0 ∧ hi r = 0 ∧ y = o i) ∨
      (lo r = 1 ∧ hi r = 0 ∧ y = i) ∨ (lo r = S 1 ∧ hi r = y)) :
    ∃ w, Checks o (cp 1 (cp 0 (cp 0 r))) i y w := by
  let f : Fn M := fun a => if a = cp 0 i then cp (S y) 0 else 0
  have hf : Inside f := by unfold f; apply graph_exists; fx
  let w := tab (S (cp 0 i)) f
  let c := cp (1 : N M) (cp 0 (cp 0 r))
  have wl : lo w = S (cp 0 i) := lo_tab _ _
  have cl : lengthOf c = 1 := lo_cp _ _
  have ck : outputOf c = 0 := by unfold outputOf c; rw [hi_cp,lo_cp]
  have cr : instruction c 0 = r := by
    unfold instruction lengthOf c opcode
    rw [hi_cp,hi_cp,lo_cp,one,pred_s,(cut_le _ _).mpr (IU823FO.refl _),back,
      iter_zero _ (s:=fun _ x => lo x) (fun _ h => h.lo),hi_cp]
  have wl_read (a : N M) (ha : a < lo w) : look w a = f a :=
    look_tab hf (wl ▸ ha)
  have loc : cp (0 : N M) i < lo w := by rw [wl]; exact next _
  refine ⟨w,?_,?_,?_⟩
  · rw [ck,cl,one]; exact next _
  · unfold Known cell
    rw [ck,ite_eq_left loc,wl_read _ loc]
    simp only [f,ite_true,lo_cp]
  · intro q hq marked
    rw [wl_read _ hq] at marked
    have z : q = cp 0 i := by
      apply Classical.byContradiction
      intro e
      unfold f at marked
      rw [ite_eq_right e,lo_zero] at marked
      exact marked rfl
    subst q
    rw [lo_cp,hi_cp,cl,cr,wl_read _ loc]
    simp only [f,ite_true,lo_cp,hi_cp,pred_s]
    refine ⟨?_,?_⟩
    · rw [one]; exact next _
    · exact h.elim Or.inl (fun v => v.elim (fun p => Or.inr (Or.inl p))
        (fun p => Or.inr (Or.inr (Or.inl p))))

end IU225.FiniteCert
