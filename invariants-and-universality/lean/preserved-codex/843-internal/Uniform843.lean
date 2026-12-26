import Dyadic843
open IU823FO IU16410 Classical
noncomputable section
namespace IU843FO
universe u
variable {M : Model.{u}} {m : M.obj}
set_option maxHeartbeats 2400000
set_option maxRecDepth 6200
open IU842 (G NN Mass mass law allY sub)
open IU821FO (Cyl Level)

def FairCyl (M : Model.{u}) (m : M.obj) :=
  ∀ (n : N M) x a, M.mem x (C M) → IU842.cyl (C M) n.v x a →
    mass (sameZF M) m a = Mass.real (fraction 1 n)

theorem frac_zero (n : N M) : Mass.real (fraction 0 n) = 0 := by
  let Z := sameZF M
  apply le_antisymm _ (Mass.nn _)
  rw [← Mass.realZero]
  apply Mass.realLe
  change idx (0 : N M) * 1 ≤ 0 * idx (IU821FO.pow n)
  rw [idx0,zero_mul,zero_mul]

theorem frac_div (j n : N M) (p : 0 < idx j) :
    (Mass.real (fraction j n)).divN p = Mass.real (fraction 1 n) := by
  apply Mass.ext
  apply (sameZF M).cutExt (Mass.divN _ _).ok (Mass.real _).ok
  intro a b ab
  let q := IU842.Q.ofRat (sameZF M) ab
  refine ((Mass.real _).readDiv p q).trans ((Mass.rational _ _).trans ?_)
  refine Iff.trans ?_ (Mass.rational q (fraction 1 n)).symm
  change idx j * q.n * idx (IU821FO.pow n) < idx j * q.d ↔
    q.n * idx (IU821FO.pow n) < idx (1 : N M) * q.d
  rw [mul_assoc,idx1,one_mul,mul_lt_mul_iff_right₀ p]

theorem frac_add (j n : N M) :
    Mass.real (fraction j n) + Mass.real (fraction 1 n) = Mass.real (fraction (S j) n) := by
  by_cases h : idx j = 0
  · have e : j = 0 := N.ext (congrArg NN.val h)
    rw [e,frac_zero,zero_add]
    rfl
  have p := lt_of_le_of_ne (NN.nonneg (idx j)) (Ne.symm h)
  have t : 0 < idx (S j) := by rw [idxS]; exact lt_trans p (NN.nextGt _)
  have x := divide_join p (show 0 < (1 : NN (sameZF M)) from zero_lt_one)
    (frac_div j n p) (divide_one (Mass.real (fraction 1 n)))
  have q : idx (S j) = idx j + 1 := by rw [idxS,NN.addOne]
  have y : (Mass.real (fraction j n) + Mass.real (fraction 1 n)).divN t =
      (Mass.real (fraction (S j) n)).divN t := by
    rw [frac_div]
    exact (show (Mass.real (fraction j n) + Mass.real (fraction 1 n)).divN t =
      (Mass.real (fraction j n) + Mass.real (fraction 1 n)).divN (add_pos p zero_lt_one)
      from by congr 1).trans x
  exact le_antisymm ((divide_order t).mp y.le) ((divide_order t).mp y.ge)

def Counted (M : Model.{u}) (m d j B : M.obj) :=
  ∃ v, G m B v ∧ ∀ a b, IU842.rat M.empty M.omega a b →
    (G v a b ↔ IU842.ratioLt M.omega a b j d)

theorem counted_iff {B : M.obj} (lm : law M.empty M.omega (allY (C M)) m)
    (bc : sub B (C M)) (j n : N M) :
    Counted M m (IU821FO.pow n).v j.v B ↔
      mass (sameZF M) m B = Mass.real (fraction j n) := by
  let Z := sameZF M
  have e (a b) (ab : IU842.rat M.empty M.omega a b) :
      G (Mass.real (fraction j n)).val a b ↔ IU842.ratioLt M.omega a b j.v (IU821FO.pow n).v :=
    (Mass.rational (IU842.Q.ofRat Z ab) (fraction j n)).trans
      (NN.ratio (i := (IU842.Q.ofRat Z ab).n) (j := (IU842.Q.ofRat Z ab).d)
        (k := idx j) (l := idx (IU821FO.pow n))).symm
  constructor
  · rintro ⟨v,bv,x⟩
    apply Mass.ext
    rw [Z.valMass lm bv]
    exact Z.cutExt (lm.1.typed bv).2 (Mass.real _).ok (fun a b r => (x a b r).trans (e a b r).symm)
  · intro eq
    have t := Z.atMass lm bc
    rw [eq] at t
    exact ⟨_,t,e⟩

theorem cyl_iff (u t : Real M) (n : N M) :
    IU842.agrees n.v u.v t.v ↔ Cyl u n = Cyl t n := by
  constructor
  · intro ag
    apply IU821FO.cyl_eq
    intro j l
    unfold bit
    exact if_congr (ag j.v l) rfl rfl
  intro e j hj
  let k : N M := ⟨j,(sameZF M).natSub n.ok j hj⟩
  have ag : IU821FO.Agree u t n := IU821FO.agreeCyl (by rw [e]; exact IU821FO.own _ _)
  exact IU821FO.bit_one.symm.trans
    ((congrArg (fun v => v = 1) (ag k hj)).to_iff.trans IU821FO.bit_one)

theorem uniform_of_cyl (lm : law M.empty M.omega (allY (C M)) m)
    (fair : FairCyl M m) : Uniform M m := by
  intro n k P card lev A ac event
  obtain ⟨u,ls⟩ := card
  let f := val M u
  let Z := sameZF M
  have : Nonempty M.obj := ⟨M.empty⟩
  obtain ⟨F,ff,read⟩ := event_series (C M)
    (fun j r => ∃ i, i < j ∧ f i = Cyl (view M r) n) (by
      intro Γ Γc j t dj dt
      apply D.exN
      apply D.and
      · exact (Num.norm (V.last _)).lt dj.up
      exact ((FnV.fixed (fnVal M u)).call (Num.norm (V.last _))).eq
        (IU821FO.cylD (RV.view dt.up) (Num.const _)))
  have test (j : N M) B (jb : G F j.v B) (t : Real M) :
      M.mem t.v B ↔ ∃ i, i < j ∧ f i = Cyl t n := by
    rw [read j B jb,view_eq,and_iff_right (real_mem t)]
  let Q := fun j : N M => j ≤ k → ∀ B, G F j.v B → Counted M m (IU821FO.pow n).v j.v B
  have step : ∀ j, Q j := by
    intro j
    apply D.ind (r:=Q) _ _ _ j
    · unfold Q
      apply D.imp
      · fd
      apply D.all
      apply D.imp
      · exact def842 (P:=G F) (by fm) (Num.norm (V.root M)).up.v (V.last _)
      exact def842 (P:=Counted M m (IU821FO.pow n).v) (by unfold Counted; fm)
        (Num.norm (V.root M)).up.v (V.last _)
    · intro _ B jb
      have e : B = M.empty := by
        apply M.ext; intro t
        refine iff_of_false ?_ (M.empty_spec _)
        intro h
        obtain ⟨_,i,hi,_⟩ := (read 0 B jb t).mp h
        exact lt0 i hi
      rw [counted_iff lm (ff.typed jb).2,e,Z.massZero lm,frac_zero]
    intro i ih ik B ib
    have lt := Sle.mp ik
    obtain ⟨L,il⟩ := ff.val i.ok
    have l := (counted_iff lm (ff.typed il).2 i n).mp (ih (le_of_lt lt) L il)
    obtain ⟨x,hx⟩ := lev _ (ls.has lt)
    obtain ⟨D',ca⟩ := Z.cylExists (C M) n.v x.v
    have dc : sub D' (C M) := fun _ h => ((ca _).mp h).1
    have ec (t : Real M) : M.mem t.v D' ↔ f i = Cyl t n := by
      refine (ca t.v).trans ((and_iff_right (show IU842.e t.v (C M) from real_mem t)).trans ((cyl_iff x t n).trans ?_))
      exact by unfold f; rw [hx]
    have d : ∀ t, M.mem t L → ¬M.mem t D' := by
      intro t tl td
      let r : Real M := ⟨t,(M.power_spec _ _).mp ((ff.typed il).2 _ tl)⟩
      obtain ⟨h,hi,hh⟩ := (test i L il r).mp tl
      have he := ls.1 h i (trans hi lt) lt (hh.trans ((ec r).mp td).symm)
      exact ne_of_lt hi he
    have un (t) : M.mem t B ↔ M.mem t L ∨ M.mem t D' := by
      by_cases tc : M.mem t (C M)
      · let r : Real M := ⟨t,(M.power_spec _ _).mp tc⟩
        change M.mem r.v B ↔ M.mem r.v L ∨ M.mem r.v D'
        rw [test _ B ib,test _ L il,ec]
        constructor
        · rintro ⟨a,h,e⟩
          rcases ltS.mp h with rfl|h
          · exact .inr e
          exact .inl ⟨a,h,e⟩
        · rintro (⟨a,h,e⟩|e)
          · exact ⟨a,ltS.mpr (.inr h),e⟩
          exact ⟨i,next i,e⟩
      exact iff_of_false (mt ((ff.typed ib).2 t) tc) (fun v =>
        tc (v.elim ((ff.typed il).2 t) (dc t)))
    rw [counted_iff lm (ff.typed ib).2,← Z.massSplit lm (ff.typed il).2 dc
      (ff.typed ib).2 d un,l,fair n _ _ (real_mem x) ca,frac_add]
  obtain ⟨B,kb⟩ := ff.val k.ok
  have eq : B = A := by
    apply M.ext; intro t
    by_cases tc : M.mem t (C M)
    · let r : Real M := ⟨t,(M.power_spec _ _).mp tc⟩
      exact (test k B kb r).trans (((event r).trans (ls.2 _)).symm)
    exact iff_of_false (mt ((ff.typed kb).2 t) tc) (mt (ac t) tc)
  subst B
  exact (counted_iff lm ac k n).mp (step k (IU823FO.refl _) _ kb)
end IU843FO
