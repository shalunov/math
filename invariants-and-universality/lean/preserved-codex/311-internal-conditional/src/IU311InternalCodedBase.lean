import IU311InternalFiniteRelabel

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
variable {d f : M.obj}

theorem view_agrees {x y : M.obj} (hx : M.mem x (Cantor M)) (hy : M.mem y (Cantor M))
    {m : N M} (h : ∀ i : N M, i < m → (M.mem i.v x ↔ M.mem i.v y)) :
    IU821FO.Agree (view M x) (view M y) m := by
  obtain ⟨a,ea⟩ := (real_iff _ _).mp hx
  obtain ⟨b,eb⟩ := (real_iff _ _).mp hy
  rw [ea,eb,view_eq,view_eq]
  intro i hi
  have e := h i hi
  rw [ea,eb] at e
  unfold bit
  simp only [e]

def codedSlot (M : Model.{u}) (d f : M.obj) (code i : N M) :=
  slotInverse M d f (lo (look code i))

theorem vSlotInverse {Γ : Type u} {A : Ctx M Γ} {k : Γ → N M} (hk : Num A k) :
    V A (fun s => slotInverse M d f (k s)) := by
  unfold slotInverse
  apply V.pick (V.const _)
  exact ((V.last A).mem (V.const d)).and (((V.const f).rd (V.last A)).eq hk.v.up)

theorem vCodedSlot {Γ : Type u} {A : Ctx M Γ} {code i : Γ → N M}
    (hc : Num A code) (hi : Num A i) : V A (fun t => codedSlot M d f (code t) (i t)) :=
  vSlotInverse (hc.look hi).lo

def CodedCylinder (M : Model.{u}) (d f : M.obj) (code : N M) (x : M.obj) :=
  ∀ i, i < lo code →
    M.mem (codedSlot M d f code i) d ∧
    read M f (codedSlot M d f code i) = (lo (look code i)).v ∧
    IU821FO.InCyl (view M (read M x (codedSlot M d f code i))) (hi (look code i))

theorem dCodedCylinder {Γ : Type u} {A : Ctx M Γ} {code : Γ → N M} {x : Γ → M.obj}
    (hc : Num A code) (hx : V A x) : D A (fun s => CodedCylinder M d f (code s) (x s)) := by
  unfold CodedCylinder
  apply D.allN
  let i := Num.norm (V.last A)
  let slot := vCodedSlot (d:=d) (f:=f) hc.up i
  exact (i.lt hc.up.lo).imp ((slot.mem (V.const _)).and
    ((((V.const f).rd slot).eq ((hc.up.look i).lo.v)).and
      (IU821FO.inCylD (RV.view (hx.up.rd slot)) ((hc.up.look i).hi))))

def codedPatch (M : Model.{u}) (d f : M.obj) (code : N M) :=
  cut M (Boards M d) (CodedCylinder M d f code)

theorem codedPatch_iff {x : M.obj} {code : N M} (hx : ArrayOn M d x) :
    M.mem x (codedPatch M d f code) ↔ CodedCylinder M d f code x :=
  (mem_cut _ (dCodedCylinder (Num.const code) (V.root M)) _).trans
    (and_iff_right ((mem_boards _ _).mpr hx))

theorem codedPatch_open (code : N M) : OpenRel M d M.empty (codedPatch M d f code) := by
  intro x hx hu
  have h := (codedPatch_iff hx.1).mp hu
  obtain ⟨s,hs⟩ := IU823FO.replace (lo code).v (f:=fun i => codedSlot M d f code (asN M i))
    (vCodedSlot (Num.const _) (Num.norm (V.root M)))
  have ss := (small_nat (lo code)).image (f:=fun i => codedSlot M d f code (asN M i))
    (vCodedSlot (Num.const _) (Num.norm (V.root M))) (b:=s)
    (fun z => (hs z).trans (exists_congr fun _ => and_congr_right fun _ => eq_comm))
  have sub : M.sub s d := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := (hs _).mp hy
    let k : N M := ⟨j,bounded_nat _ _ hj⟩
    have e := (h k hj).1
    change M.mem (codedSlot M d f code (asN M k.v)) d
    rwa [asN_v]
  obtain ⟨N,wide⟩ := IU622F.uniform (P:=fun i j => lo (hi (look code i)) ≤ j)
    (((Num.const code).look (Num.norm (V.last (base M)).up)).hi.lo.le (Num.norm (V.last (base M).up)))
    (fun _ _ _ e r => ll r e) (lo code) (fun i _ => ⟨_,refl _⟩)
  refine ⟨s,ss,sub,N,fun y hy cy => (codedPatch_iff hy.1).mpr ?_⟩
  intro k hk
  obtain ⟨mem,r,hit⟩ := h k hk
  refine ⟨mem,r,hit.transfer (view_agrees (hx.1.2 _ mem) (hy.1.2 _ mem) ?_)⟩
  intro i hi
  apply cy
  · exact (hs _).mpr ⟨k.v,hk,by rw [asN_v]⟩
  · exact tll hi (wide k hk)

def patchCodeFrom (M : Model.{u}) (f p x : M.obj) (n l : N M) :=
  IU823FO.tab n (fun i => cp (asN M (read M f (read M p i.v)))
    (IU821FO.Cyl (view M (read M x (read M p i.v))) l))

theorem patchCodeFrom_at (f p x : M.obj) {n l i : N M} (hi : i < n) :
    look (patchCodeFrom M f p x n l) i =
      cp (asN M (read M f (read M p i.v))) (IU821FO.Cyl (view M (read M x (read M p i.v))) l) := by
  let k := Num.norm (V.root M)
  let u := (V.const p).rd k.v
  have e : RV (base M) (fun i => view M (read M x (read M p (asN M i).v))) :=
    RV.view ((V.const x).rd u)
  have inside : Inside (fun i => cp (asN M (read M f (read M p i.v)))
      (IU821FO.Cyl (view M (read M x (read M p i.v))) l)) := by
    apply graph_exists
    apply (Num.norm ((V.const f).rd u)).cp
    exact Num.tab (Num.const l) e.bit
  exact look_tab inside hi

theorem codedPatch_refines {U : M.obj} (fi : Injects M d f)
    (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega) (hU : Patch M d M.empty U) :
    ∃ code : N M, Patch M d M.empty (codedPatch M d f code) ∧
      ∀ x, Fits M d M.empty x → M.mem x (codedPatch M d f code) → M.mem x U := by
  obtain ⟨x,hx,xu⟩ := hU.2
  obtain ⟨s,hs,sd,l,force⟩ := hU.1 x hx xu
  obtain ⟨n,p,rp⟩ := finite_roster hs
  let w := patchCodeFrom M f p x n l
  have len : lo w = n := lo_tab _ _
  have ri (i : N M) (hi : i < n) := sd _ ((rp.range _).mpr ⟨i.v,hi,rfl⟩)
  have sl (i : N M) (hi : i < n) : codedSlot M d f w i = read M p i.v := by
    unfold codedSlot
    rw [patchCodeFrom_at _ _ _ hi,lo_cp]
    exact slotInverse_value fi (ri i hi) (toN _ (ri i hi))
  have inX : CodedCylinder M d f w x := by
    intro i ih
    have hi : i < n := len ▸ ih
    rw [sl i hi,patchCodeFrom_at _ _ _ hi,lo_cp,hi_cp]
    refine ⟨ri i hi,?_,IU821FO.own _ _⟩
    exact (congrArg N.v (asN_v (⟨_,toN _ (ri i hi)⟩ : N M))).symm
  refine ⟨w,⟨codedPatch_open w,x,hx,(codedPatch_iff hx.1).mpr inX⟩,fun y hy h => ?_⟩
  apply force y hy
  intro k ks j jl
  obtain ⟨r,hnr,e⟩ := (rp.range k).mp ks
  let i : N M := ⟨r,bounded_nat n _ hnr⟩
  have inW : i < lo w := len.symm ▸ hnr
  have z := ((codedPatch_iff hy.1).mp h i inW).2.2
  rw [sl i hnr,patchCodeFrom_at _ _ _ hnr,hi_cp] at z
  change read M p i.v = k at e
  rw [e] at z
  have bits := IU821FO.agreeCyl z j jl
  exact (view_mem (hx.1.2 k (sd _ ks)) j).symm.trans
    (Iff.trans (by rw [bits]) (view_mem (hy.1.2 k (sd _ ks)) j))

/-- A canonical, uniformly first-order code for the whole internally
countable basis. No chart, arbitrary choices, or external enumeration. -/
theorem coded_base (fi : Injects M d f)
    (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega) :
    BaseOf M d M.empty (tab M M.omega (fun k => codedPatch M d f (asN M k))) := by
  have defn : V (base M) (fun k => codedPatch M d f (asN M k)) :=
    vCut (V.const _) (dCodedCylinder (Num.norm (V.root M)).up (V.last _))
  have spec := tab_spec M.omega defn
  refine ⟨spec.1,fun U hU => ?_⟩
  obtain ⟨w,h,q⟩ := codedPatch_refines fi toN hU
  refine ⟨w,?_,?_⟩
  · rw [spec.2 _ w.ok,asN_v]
    exact h
  · intro y hy he
    rw [spec.2 _ w.ok,asN_v] at he
    exact q y hy he

end IU311Internal

#print axioms IU311Internal.coded_base
