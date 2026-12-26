import IU311InternalOrdinalOwner

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2350000
set_option maxRecDepth 7600

variable {d f g : M.obj}

theorem code_two_open_sets {U Vv : M.obj}
    (fi : Injects M d f) (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (ou : OpenRel M d M.empty U) (ov : OpenRel M d M.empty Vv) :
    ∃ b : Real M, (∀ x, Fits M d M.empty x →
      (M.mem x (DecodedOpen M d f b 0) ↔ M.mem x U) ∧
      (M.mem x (DecodedOpen M d f b 1) ↔ M.mem x Vv)) := by
  let SetAt (j : N M) := if j = 0 then U else Vv
  let k := Num.norm (V.root M)
  have e : V (base M) (fun t => SetAt (lo (asN M t))) :=
    V.ite (k.lo.eq (Num.const 0)) (V.const U) (V.const Vv)
  obtain ⟨B,hB⟩ := sep M.omega (dBoxIn (V.const d) (V.const f) e k.hi)
  let r : Real M := ⟨B,fun z hz => ((hB z).mp hz).1⟩
  have exactBox (j k : N M) : M.mem (cp j k).v r.v ↔ BoxIn M d f (SetAt j) k := by
    change M.mem (cp j k).v B ↔ _
    rw [hB,asN_v,lo_cp,hi_cp,and_iff_right (cp j k).ok]
  have ex (x) (hx : Fits M d M.empty x) (j : N M) (open' : OpenRel M d M.empty (SetAt j)) :
      M.mem x (DecodedOpen M d f r j) ↔ M.mem x (SetAt j) := by
    rw [decodedOpen_iff hx.1]
    refine ⟨fun ⟨k,b,is⟩ => (exactBox j k).mp b x hx is,fun e => ?_⟩
    obtain ⟨k,hit,inside⟩ := codedPatch_at_point fi fn' open' hx e
    exact ⟨k,(exactBox j k).mpr inside,hit⟩
  have u : SetAt 0 = U := ite_eq_left rfl
  have v : SetAt 1 = Vv := ite_eq_right (sn 0)
  refine ⟨r,fun x hx => ⟨?_,?_⟩⟩
  · rw [← u]
    exact ex x hx 0 (u.symm ▸ ou)
  · rw [← v]
    exact ex x hx 1 (v.symm ▸ ov)

theorem OpenRel.congr_fits {U Vv : M.obj} (ou : OpenRel M d M.empty U)
    (eq : ∀ x, Fits M d M.empty x → (M.mem x Vv ↔ M.mem x U)) :
    OpenRel M d M.empty Vv := by
  intro x hx h
  obtain ⟨a,ha,sub,n,policy⟩ := ou x hx ((eq x hx).mp h)
  exact ⟨a,ha,sub,n,fun y hy k => (eq y hy).mpr (policy y hy k)⟩

/-- Internal observation zero detects the padding symbol; a successor
observation detects exactly one actual bit of the selected real. -/
def listObservation (M : Model.{u}) (g : M.obj) (i k : N M) (x : M.obj) :=
  let r := read M (read M g x) i.v
  if k = 0 then M.mem r (Cantor M) else M.mem (pred k).v r

theorem dListObservation {Γ : Type u} {A : Ctx M Γ} {i k : Γ → N M} {x : Γ → M.obj}
    (hi : Num A i) (hk : Num A k) (hx : V A x) :
    D A (fun s => listObservation M g (i s) (k s) (x s)) := by
  unfold listObservation
  let r := ((V.const g).rd hx).rd hi.v
  have de := hk.eq (Num.const 0)
  refine ((de.and (r.mem (V.const (Cantor M)))).or (de.neg.and (hk.pred.v.mem r))).congr ?_
  intro a
  by_cases h : k a = 0 <;> simp only [h,ite_true,ite_false,not_true_eq_false,not_false_eq_true,
    true_and,false_and,or_false,false_or]

def ChoiceOfOpens (M : Model.{u}) (d f g : M.obj) (q : N M) (B : Real M) :=
  let U := DecodedOpen M d f B 0
  let Vv := DecodedOpen M d f B 1
  OpenRel M d M.empty U ∧ OpenRel M d M.empty Vv ∧
  Residual M d M.empty (fun x =>
    (listObservation M g (lo q) (hi q) x ↔ M.mem x U) ∧
    (¬ listObservation M g (lo q) (hi q) x ↔ M.mem x Vv))

theorem choiceOfOpens_def : IU821FO.ChoiceDef M (ChoiceOfOpens M d f g) := by
  intro Γ A q B hq hB
  unfold ChoiceOfOpens
  let U := vDecodedOpen (V.const d) (V.const f) hB (Num.const 0)
  let Vv := vDecodedOpen (V.const d) (V.const f) hB (Num.const 1)
  apply D.and (dOpen (V.const _) (V.const _) U)
  apply D.and (dOpen (V.const _) (V.const _) Vv)
  apply dResidual (V.const _) (V.const _)
  let ob := dListObservation (g:=g) hq.up.lo hq.up.hi (V.last A)
  exact (ob.iff ((V.last A).mem U.up)).and (ob.neg.iff ((V.last A).mem Vv.up))

theorem exists_ChoiceOfOpens (ad : AD M) (fi : Injects M d f)
    (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega) (q : N M) :
    ∃ B : Real M, ChoiceOfOpens M d f g q B := by
  let Q (x : M.obj) := listObservation M g (lo q) (hi q) x
  have de : D (base M) Q := dListObservation (Num.const _) (Num.const _) (V.root M)
  have bp := marked_bp_of_AD ad (empty_mark M d) fi fn'
  obtain ⟨U,ou,ru⟩ := bp Q de
  obtain ⟨Vv,ov,rv⟩ := bp (fun x => ¬ Q x) de.neg
  obtain ⟨B,eq⟩ := code_two_open_sets fi fn' ou ov
  exact ⟨B,ou.congr_fits (fun x hx => (eq x hx).1),
    ov.congr_fits (fun x hx => (eq x hx).2),
    (ru.and rv).mono fun x hx h => ⟨h.1.trans (eq x hx).1.symm,h.2.trans (eq x hx).2.symm⟩⟩

def ContinuityOnBank (M : Model.{u}) (d g G : M.obj) :=
  ∀ x, Fits M d M.empty x → Pass M G x → ∀ i k : N M,
    ∃ U, OpenRel M d M.empty U ∧ M.mem x U ∧
      ∀ y, Fits M d M.empty y → Pass M G y → M.mem y U →
        (listObservation M g i k y ↔ listObservation M g i k x)

theorem actual_relative_continuity_bank (ad : AD M) (fi : Injects M d f)
    (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega) :
    ∃ G, Tests M d M.empty G ∧ ContinuityOnBank M d g G := by
  obtain ⟨S,hasS⟩ := IU821FO.real_choice ad (choiceOfOpens_def (d:=d) (f:=f) (g:=g))
    (exists_ChoiceOfOpens ad fi fn')
  let F (n : N M) := IU821FO.entry M S n
  let Q (q x : M.obj) :=
    let s := asN M q
    (listObservation M g (lo s) (hi s) x ↔ M.mem x (DecodedOpen M d f (F s) 0)) ∧
      (¬ listObservation M g (lo s) (hi s) x ↔ M.mem x (DecodedOpen M d f (F s) 1))
  have de : D (base M).up (fun t => Q t.1 t.2) := by
    unfold Q
    let q := (Num.norm (V.root M)).up
    let r := IU821FO.entryD (V.const S) q
    let P := dListObservation (g:=g) q.lo q.hi (V.last (base M))
    exact (P.iff ((V.last (base M)).mem (vDecodedOpen (V.const d) (V.const f) r (Num.const 0)))).and
      (P.neg.iff ((V.last (base M)).mem (vDecodedOpen (V.const d) (V.const f) r (Num.const 1))))
  have R (q : N M) : Residual M d M.empty (Q q.v) := by
    unfold Q
    rw [asN_v]
    exact (hasS q).2.2
  obtain ⟨G,gt,pass⟩ := marked_omegaMeet_of_AD ad (empty_mark M d) fi fn' Q de R
  have obs (i k : N M) (x : M.obj) (hx : Fits M d M.empty x) (p : Pass M G x) :
      (listObservation M g i k x ↔ M.mem x (DecodedOpen M d f (F (cp i k)) 0)) ∧
      (¬ listObservation M g i k x ↔ M.mem x (DecodedOpen M d f (F (cp i k)) 1)) := by
    have e := pass x hx p (cp i k)
    unfold Q at e
    simpa only [asN_v,lo_cp,hi_cp] using e
  refine ⟨G,gt,fun x hx h i k => ?_⟩
  by_cases P : listObservation M g i k x
  · exact ⟨_,(hasS (cp i k)).1,(obs i k x hx h).1.mp P,
      fun y hy p Yu => ⟨fun _ => P,fun _ => (obs i k y hy p).1.mpr Yu⟩⟩
  · exact ⟨_,(hasS (cp i k)).2.1,(obs i k x hx h).2.mp P,
      fun y hy p Yu => ⟨fun q => ((obs i k y hy p).2.mpr Yu q).elim,fun q => (P q).elim⟩⟩


structure ContinuousEnumeration (M : Model.{u}) (d L g G : M.obj) : Prop where
  graph : On M (Boards M d) g
  tests : Tests M d M.empty G
  values : ∀ x, Fits M d M.empty x → Pass M G x →
    Pad M (read M g x) ∧ Ranges M (read M g x) (read M L x)
  bits : ContinuityOnBank M d g G

theorem actual_continuous_enumeration {L : M.obj} (ad : AD M) (fi : Injects M d f)
    (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega) (l : BoardList M d L) :
    ∃ g G, ContinuousEnumeration M d L g G := by
  obtain ⟨g,gr,enum,_⟩ := one_lift (actual_selection ad (empty_mark M d) fi fn'
    (marked_bp_of_AD ad (empty_mark M d) fi fn')) l
  obtain ⟨T,tt,cont⟩ := actual_relative_continuity_bank (g:=g) ad fi fn'
  have tp : Residual M d M.empty (Pass M T) := ⟨T,tt,fun _ _ e => e⟩
  obtain ⟨G,t,fit⟩ := enum.and tp
  refine ⟨g,G,gr,t,fun x hx p => ((enum_pair _ _ _ _ _).mp (fit x hx p).1).2,?_⟩
  intro x hx p i k
  obtain ⟨U,uo,ux,h⟩ := cont x hx (fit x hx p).2 i k
  exact ⟨U,uo,ux,fun y hy p' e => h y hy (fit y hy p').2 e⟩

theorem ContinuityOnBank.separate_real {g G x w : M.obj} (cont : ContinuityOnBank M d g G)
    (hx : Fits M d M.empty x) (pass : Pass M G x) (i : N M)
    (wr : M.mem w (Cantor M)) (neq : read M (read M g x) i.v ≠ w) :
    ∃ U, OpenRel M d M.empty U ∧ M.mem x U ∧
       ∀ y, Fits M d M.empty y → Pass M G y → M.mem y U →
         read M (read M g y) i.v ≠ w := by
  let r := read M (read M g x) i.v
  by_cases h : M.mem r (Cantor M)
  · obtain ⟨k,ne⟩ : ∃ k : N M, ¬ (M.mem k.v r ↔ M.mem k.v w) := by
      apply Classical.byContradiction
      intro ex
      apply neq
      apply M.ext
      intro z
      by_cases zt : M.mem z M.omega
      · exact Classical.byContradiction fun e => ex ⟨⟨z,zt⟩,e⟩
      · exact ⟨fun h' => (zt ((M.power_spec _ _).mp h _ h')).elim,
          fun h' => (zt ((M.power_spec _ _).mp wr _ h')).elim⟩
    obtain ⟨U,uo,ux,e⟩ := cont x hx pass i (S k)
    refine ⟨U,uo,ux,fun y hy yp yu eq => ne ?_⟩
    have O := e y hy yp yu
    unfold listObservation at O
    dsimp only at O
    rw [ite_eq_right (sn k),ite_eq_right (sn k),pred_s,eq] at O
    exact O.symm
  · obtain ⟨U,uo,ux,e⟩ := cont x hx pass i 0
    refine ⟨U,uo,ux,fun y hy yp yu eq => h ?_⟩
    have O := e y hy yp yu
    unfold listObservation at O
    dsimp only at O
    rw [ite_eq_left rfl,ite_eq_left rfl,eq] at O
    exact O.mp wr

end IU311Internal

#print axioms IU311Internal.actual_relative_continuity_bank
#print axioms IU311Internal.actual_continuous_enumeration
#print axioms IU311Internal.ContinuityOnBank.separate_real
