module
public import SKColdLineMeshGeometry

@[expose] public section
noncomputable section
open Finset Set
open scoped Classical ENNReal
namespace SKCold.Current

abbrev LineMeshN (r D : ℕ) := 2*(r*D)
abbrev LineMeshV (r D : ℕ) := Fin (LineMeshN r D+1)

abbrev ActiveLineLabel (r D : ℕ) :=
  {e : LineIndex (Fin D) r D //
    (finiteLineLabels (Fin D) r D e).1.2 =
      physicalDisp ((finiteLineLabels (Fin D) r D e).2:ℕ)}

abbrev ClipPair (r D : ℕ) :=
  {p : LineMeshV r D × LineMeshV r D // p.1<p.2 ∧ p.2.val-p.1.val<D}

abbrev OpenClipLabel (r D : ℕ) := Fin (LineMeshN r D) ⊕ ClipPair r D

def liveA {r D : ℕ} (e : ActiveLineLabel r D) : LineMeshV r D :=
  (lineMeshVertexEquiv r D).symm (finiteLineSrc e.val)

def liveB {r D : ℕ} (e : ActiveLineLabel r D) : LineMeshV r D :=
  (lineMeshVertexEquiv r D).symm (finiteLineDst e.val)

def liveTag {r D : ℕ} (e : ActiveLineLabel r D) : Fin D :=
  (finiteLineLabels (Fin D) r D e.val).2

theorem live_delta {r D : ℕ} (e : ActiveLineLabel r D) :
    ((liveB e).val:ℤ)-(liveA e).val=(physicalDisp (liveTag e):ℤ) :=
  lineMesh_activeLabel_delta e.val e.property

theorem live_increasing {r D : ℕ} (e : ActiveLineLabel r D) : liveA e<liveB e :=
  lineMesh_activeLabel_order e.val e.property

theorem live_ret_tag {r D : ℕ} (e : ActiveLineLabel r D) (h : (liveTag e:ℕ)≠0) :
    (liveB e).val-(liveA e).val=(liveTag e:ℕ) := by
  have d := live_delta e
  have hh : physicalDisp (liveTag e)=(liveTag e:ℕ) := by
    cases e₀ : (liveTag e:ℕ) with
    | zero => exact False.elim (h e₀)
    | succ n => simp [physicalDisp]
  rw [hh] at d
  omega

theorem live_free_next {r D : ℕ} (e : ActiveLineLabel r D) (h : (liveTag e:ℕ)=0) :
    (liveB e).val=(liveA e).val+1 := by
  have d := live_delta e
  rw [h] at d
  simp only [physicalDisp,Nat.cast_one] at d
  omega

def liveToOpen {r D : ℕ} (e : ActiveLineLabel r D) : OpenClipLabel r D :=
  if h : (liveTag e:ℕ)=0 then
    Sum.inl ⟨(liveA e).val,by
      have hB := (liveB e).isLt
      rw [live_free_next e h] at hB
      omega⟩
  else Sum.inr ⟨(liveA e,liveB e),live_increasing e,
    (live_ret_tag e h).trans_lt (liveTag e).isLt⟩

theorem live_ext {r D : ℕ} {e f : ActiveLineLabel r D}
    (ha : liveA e=liveA f) (_hb : liveB e=liveB f) (hT : liveTag e=liveTag f) : e=f := by
  apply Subtype.ext
  apply (finiteLineLabels (Fin D) r D).injective
  have hs := (lineMeshVertexEquiv r D).symm.injective ha
  change finiteLineSrc e.val=finiteLineSrc f.val at hs
  have hst := congrArg Subtype.val hs
  have hea : (finiteLineLabels (Fin D) r D e.val).1.1 =
      (finiteLineLabels (Fin D) r D f.val).1.1 := hst
  exact Prod.ext (Prod.ext hea (e.property.trans ((congrArg
    (fun n : Fin D=>physicalDisp (n:ℕ)) hT).trans f.property.symm))) hT

def makeLive {r D : ℕ} (a b : ↥(lineSites r D)) (l : Fin D)
    (eq : b.val=a.val+(physicalDisp (l:ℕ):ℤ)) (hl : physicalDisp (l:ℕ)≤D) :
    ActiveLineLabel r D :=
  ⟨⟨((a.val,physicalDisp (l:ℕ)),l),Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨a.property,Finset.mem_range.mpr (Nat.lt_succ_of_le hl)⟩,
        Finset.mem_univ _⟩,
      eq ▸ b.property⟩⟩,rfl⟩

theorem makeLive_A {r D : ℕ} (a b : ↥(lineSites r D)) (l : Fin D) (eq) (hl) :
    liveA (makeLive a b l eq hl)=(lineMeshVertexEquiv r D).symm a := rfl

theorem makeLive_B {r D : ℕ} (a b : ↥(lineSites r D)) (l : Fin D) (eq) (hl) :
    liveB (makeLive a b l eq hl)=(lineMeshVertexEquiv r D).symm b := by
  unfold liveB
  congr 1
  exact Subtype.ext eq.symm

theorem makeLive_tag {r D : ℕ} (a b : ↥(lineSites r D)) (l : Fin D) (eq) (hl) :
    liveTag (makeLive a b l eq hl)=l := rfl

theorem liveToOpen_injective {r D : ℕ} : Function.Injective (@liveToOpen r D) := by
  intro e f h
  by_cases he : (liveTag e:ℕ)=0 <;> by_cases hf : (liveTag f:ℕ)=0
  · simp only [liveToOpen,dif_pos he,dif_pos hf] at h
    have ha : liveA e=liveA f := Fin.ext (congrArg (fun x : Fin (LineMeshN r D)=>x.val) (Sum.inl.inj h))
    exact live_ext ha
      (Fin.ext (by rw [live_free_next e he,live_free_next f hf,ha]))
      (Fin.ext (he.trans hf.symm))
  · simp only [liveToOpen,dif_pos he,dif_neg hf] at h
    cases h
  · simp only [liveToOpen,dif_neg he,dif_pos hf] at h
    cases h
  · simp only [liveToOpen,dif_neg he,dif_neg hf] at h
    have hp : (liveA e,liveB e)=(liveA f,liveB f) := congrArg Subtype.val (Sum.inr.inj h)
    have ha : liveA e=liveA f := congrArg Prod.fst hp
    have hb : liveB e=liveB f := congrArg Prod.snd hp
    apply live_ext ha hb
    apply Fin.ext
    rw [← live_ret_tag e he,← live_ret_tag f hf,ha,hb]

theorem liveToOpen_surjective {r D : ℕ} : Function.Surjective (@liveToOpen r D) := by
  intro p
  let v := lineMeshVertexEquiv r D
  cases p with
  | inl i =>
    have hD : 0<D := by
      by_contra h
      have hz : D=0 := Nat.eq_zero_of_not_pos h
      have hi := i.isLt
      simp [LineMeshN,hz] at hi
    let q : Fin D := ⟨0,hD⟩
    let a := v i.castSucc
    let b := v i.succ
    have e : b.val=a.val+(physicalDisp (q:ℕ):ℤ) := by
      change (v i.succ).val=(v i.castSucc).val+1
      simp only [v,lineMeshVertexEquiv_val,Fin.val_succ,Fin.val_castSucc,Nat.cast_succ]
      ring
    let f := makeLive a b q e (by exact hD)
    have ha : liveA f=i.castSucc := (makeLive_A a b q e _).trans (v.symm_apply_apply _)
    have ht : (liveTag f:ℕ)=0 := congrArg Fin.val (makeLive_tag a b q e _)
    refine ⟨f,?_⟩
    rw [liveToOpen,dif_pos ht]
    exact congrArg Sum.inl (Fin.ext (congrArg (fun x : LineMeshV r D=>x.val) ha))
  | inr p =>
    let i := p.val.1
    let j := p.val.2
    let d := j.val-i.val
    have hd : 0<d := Nat.sub_pos_of_lt p.property.1
    have hdD : d<D := p.property.2
    let q : Fin D := ⟨d,hdD⟩
    have disp : physicalDisp (q:ℕ)=d := by
      change physicalDisp d=d
      cases he : d with
      | zero => exact False.elim (hd.ne' he)
      | succ n => rfl
    let a := v i
    let b := v j
    have e : b.val=a.val+(physicalDisp (q:ℕ):ℤ) := by
      have hj : i.val≤j.val := p.property.1.le
      change (v j).val=(v i).val+(physicalDisp (q:ℕ):ℤ)
      rw [disp]
      simp only [v,lineMeshVertexEquiv_val,d,Nat.cast_sub hj]
      ring
    let f := makeLive a b q e (by rw [disp]; exact hdD.le)
    have ha : liveA f=i := (makeLive_A a b q e _).trans (v.symm_apply_apply _)
    have hb : liveB f=j := (makeLive_B a b q e _).trans (v.symm_apply_apply _)
    have ht : (liveTag f:ℕ)=d := congrArg Fin.val (makeLive_tag a b q e _)
    refine ⟨f,?_⟩
    rw [liveToOpen,dif_neg (ht.trans_ne hd.ne')]
    apply congrArg Sum.inr
    exact Subtype.ext (Prod.ext ha hb)

/-- Literal labeled-edge reindex: the free nearest edge is a separate
    label from the retarded nearest edge, with each positive retarded
    displacement counted exactly once before the ordered half-action. -/
def liveToOpenEquiv (r D : ℕ) : ActiveLineLabel r D ≃ OpenClipLabel r D :=
  Equiv.ofBijective liveToOpen ⟨liveToOpen_injective,liveToOpen_surjective⟩

end SKCold.Current
end

#print axioms SKCold.Current.liveToOpen
#print axioms SKCold.Current.live_ext
#print axioms SKCold.Current.makeLive

#print axioms SKCold.Current.liveToOpenEquiv
