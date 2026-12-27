import IU1772SignedCut
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}

/-! Compile an actual formula about a ground label and names in the
preparation into a ground matrix, before choosing the generic. -/

variable (P : InternalForcing M) (B : GroundZF M)
variable {w : Nat → ZFSet.{u}}

def events (P : InternalForcing M) (X : ZFSet.{u}) (v : Nat → ZFSet.{u}) (a : Sentence) :=
  pairSep (fun x p => Forces M P.carrier P.orderCode p (push (checkName P x) v) a)
    X P.carrier

include B in
theorem events_mem (hx : X ∈ M) (hw : Names P w) (φ : Sentence) :
    events P X w φ ∈ M := by
  have m := B.basic.checkFragment P
  have W := ground_space P B
  obtain ⟨D,hd,d⟩ := checkGraph P m hx
  have good := CheckFormula.correct P m.toGroundBase d.1
  have all := (CheckFormula.entry P good (CheckFormula.canonical P m.toGroundBase d)).2.2
  have form : Defin M (Param M) (fun y =>
      ∃ x ∈ M, ∃ p ∈ M, ∃ l ∈ M, y = pair x p ∧ pair x l ∈ D ∧
        Forces M P.carrier P.orderCode p (push l w) φ) := by
    have hf : Defin M (More (More (More (Param M)))) (fun z =>
        Forces M P.carrier P.orderCode z.2.1 (push z.1 w) φ) := by
      refine def_force (V := More (More (More (Param M)))) (v := fun z => push z.1 w) φ (More.old (More.old (More.old (Param.const P.carrier_mem))))
        (More.old (More.old (More.old (Param.const P.order_mem)))) (More.old More.new) ?_
      rintro (_|k)
      · exact More.new
      · exact More.old (More.old (More.old (Param.const (hw k).1)))
    exact .ex (.ex (.ex (.conj (.pairIs (More.old (More.old More.new)) (More.old More.new)
      (More.old (More.old (More.old Param.arg)))) (.conj (.edge (More.old (More.old More.new)) More.new
      (More.old (More.old (More.old (Param.const hd))))) hf))))
  obtain ⟨A,ha,h⟩ := cut P B (W.prod hx P.carrier_mem) form
  suffices A = events P X w φ by rwa [← this]
  apply ZFSet.ext
  intro y
  rw [h]
  constructor
  · rintro ⟨s,x,_,p,_,l,_,rfl,e,k⟩
    rw [(CheckFormula.entry P good e).1] at k
    exact rel_pair.mpr ⟨(pair_mem_prod.mp s).1,(pair_mem_prod.mp s).2,k⟩
  · intro k
    obtain ⟨x,h,p,hp,rfl,e⟩ := mem_pairSep.mp k
    exact ⟨pair_mem_prod.mpr ⟨h,hp⟩,_,W.down hx h,_,W.down P.carrier_mem hp,_,
      checkName_mem P m (W.down hx h),rfl,all _ h,e⟩

include B in
theorem events_read (hx : X ∈ M) (hw : Names P w) (φ : Sentence)
    {G : Set P.Conditions} (hG : Generic P G) (ha : a ∈ X) :
    (∃ p ∈ G, pair a p.val ∈ events P X w φ) ↔
      Holds (extension P G) (push a (fun j => val P G (w j))) φ := by
  have nm := hw.more (checkName_mem P (B.basic.checkFragment P) (P.down hx ha))
    (hereditary_checkName P a)
  have e : (fun j => val P G ((push (checkName P a) w) j)) =
      push a (fun j => val P G (w j)) := by
    funext j
    cases j with
    | zero => exact val_checkName P G hG.nonempty a
    | succ => rfl
  rw [← e,forcing_truth B hG _ nm]
  exact exists_congr fun p => and_congr_right fun _ => rel_pair.trans
    ((and_iff_right ha).trans (and_iff_right p.property))

include B in
theorem by_formula (W : Space M) (Q : InternalForcing M) (hn : n ∈ M) (ht : t ∈ M)
    (hk : K ∈ M) (hw : Names P w) (φ : Sentence) :
    let V := events P (prod t t) w φ
    ∃ hv : V ∈ M,
      let A := together W P Q
      let U := lifted W P Q n t V
      let s := stageInput W P Q hn ht hk hv
      ∃ Z : Code P, ReadsTable P V Z ∧
      ∀ G : Set s.next.Conditions, Generic s.next G →
        let Ga := s.prefixFilter G
        let Gp := front W P Q Ga
        Generic A Ga ∧ Generic P Gp ∧
        ∀ x ∈ t, ∀ z ∈ t, (∃ p ∈ Ga, One M A.carrier A.orderCode U t p.val (image x z)) ↔
          x ∈ z ∧ ∃ j ∈ t, Index M n t x j ∧
            Holds (extension P Gp) (push (pair j z) (fun k => val P Gp (w k))) φ := by
  intro V
  have hx := W.prod ht ht
  have hv := events_mem P B hx hw φ
  refine ⟨hv,?_⟩
  intro A U s
  obtain ⟨Z,Y,hZ,hY,h⟩ := lifted_names W P Q B hn ht hv rel_sub
  refine ⟨Z,hZ,?_⟩
  intro G hG Ga Gp
  have ga := s.generic hG
  have gp := front_generic W P Q ga
  refine ⟨ga,gp,?_⟩
  intro x hx' z hz
  rw [image_read W ht hx' hz ga s.window hY,h ga x hx' z hz,and_iff_right_of_imp And.left]
  refine and_congr_right fun _ => exists_congr fun j => and_congr_right fun hj => ?_
  rw [hZ gp,events_read P B hx hw φ gp (pair_mem_prod.mpr ⟨hj,hz⟩)]

end MixedBV.Ground.Relative.Native.Signed
end
