import IU611RankWitness

/-! Concurrent rank bounds for each subformula and the internal rule to climb to a reflecting rank. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable [z : ZF M] {a b c d e f g h i j k l m n p q r s t v w x y : M.obj}

def VBounds (M : Sets.{u}) [ZF M] (b v : M.obj) : Formula → Prop
  | .imp φ ψ => VBounds M b v φ ∧ VBounds M b v ψ
  | .all φ => VProbe M φ b v (width (.all φ)) (env M.empty) ∧ VBounds M b v φ
  | _ => True

theorem D.vBounds {b v : α → M.obj} (hb : E.V b) (hv : E.V v) (φ : Formula) :
    D E (fun x => VBounds M (b x) (v x) φ) := by
  induction φ with
  | bot | mem | eq => exact D.trueH _
  | imp φ ψ ih jh => exact ih.and jh
  | all φ ih => exact (D.vProbe (s:=fun _ => env M.empty) hb hv (fun _ => E.constant _)
      φ (width (.all φ))).and ih

theorem vBoundsMono {φ : Formula} (sub : M.sub v w) (h : VBounds M b v φ) :
    VBounds M b w φ := by
  induction φ with
  | bot | mem | eq => trivial
  | imp φ ψ ih jh => exact ⟨ih h.1,jh h.2⟩
  | all φ ih => exact ⟨vProbeMono sub h.1,ih h.2⟩

theorem vBoundsExists (b : M.obj) (φ : Formula) : ∃ i v, VStage M i v ∧ VBounds M b v φ := by
  induction φ with
  | bot | mem | eq =>
    obtain ⟨_,g⟩ := vExists (emptyOrdinal M)
    exact ⟨_,_,g,True.intro⟩
  | imp φ ψ ih jh =>
    obtain ⟨i,t,ht,h⟩ := ih
    obtain ⟨j,v,hv,k⟩ := jh
    rcases compareSub ht.1 hv.1 with l|l
    · exact ⟨_,_,hv,vBoundsMono (ht.mono hv l) h,k⟩
    exact ⟨_,_,ht,h,vBoundsMono (hv.mono ht l) k⟩
  | all φ ih =>
    obtain ⟨i,t,ht,h⟩ := ih
    obtain ⟨j,v,hv,k⟩ := vProbeExists b φ (env M.empty) (width (.all φ))
    rcases compareSub ht.1 hv.1 with l|l
    · exact ⟨_,_,hv,k,vBoundsMono (ht.mono hv l) h⟩
    exact ⟨_,_,ht,vProbeMono (hv.mono ht l) k,h⟩

def VBeyond (M : Sets.{u}) [ZF M] (l : M.obj) (φ : Formula) (f j : M.obj) :=
  ∃ i b v, Roof M l f i ∧ VStage M i b ∧ VStage M j v ∧ M.mem i j ∧ VBounds M b v φ

def VNext (M : Sets.{u}) [ZF M] (l : M.obj) (φ : Formula) (f j : M.obj) :=
  M.Ordinal j ∧ VBeyond M l φ f j ∧ ∀ k, M.mem k j → ¬ VBeyond M l φ f k

theorem D.vBeyond {l f j : α → M.obj} (hl : E.V l) (hf : E.V f) (hj : E.V j)
    (φ : Formula) : D E (fun x => VBeyond M (l x) φ (f x) (j x)) := by
  unfold VBeyond
  repeat' first | apply D.roof | apply D.vBounds | first | apply D.vStage | foStep

theorem D.vNextD {l f j : α → M.obj} (hl : E.V l) (hf : E.V f) (hj : E.V j)
    (φ : Formula) : D E (fun x => VNext M (l x) φ (f x) (j x)) := by
  unfold VNext
  repeat' first | apply D.vBeyond | first | apply D.vStage | foStep

theorem vNextExists (hl : M.Ordinal l) (φ : Formula) (f : M.obj) :
    ∃ j, VNext M l φ f j ∧ ∀ k, VNext M l φ f k → k = j := by
  obtain ⟨i,hi,h⟩ := roofExists hl f
  obtain ⟨b,hb⟩ := vExists hi
  obtain ⟨j,v,hv,k⟩ := vBoundsExists b φ
  have ex : ∃ j, M.Ordinal j ∧ VBeyond M l φ f j := by
    rcases compareSub (succOrdinal hi) hv.1 with e|e
    · exact ⟨_,hv.1,_,_,_,h,hb,hv,e i (succMem.mpr (.inr rfl)),k⟩
    obtain ⟨w,hw⟩ := vExists (succOrdinal hi)
    exact ⟨_,hw.1,_,_,_,h,hb,hw,succMem.mpr (.inr rfl),vBoundsMono (hv.mono hw e) k⟩
  have d : D (Context.base M) (VBeyond M l φ f) := by
    apply D.vBeyond <;> fo
  obtain ⟨j,hj,p,m⟩ := leastOrd d ex
  exact ⟨_,⟨hj,p,m⟩,fun _ q => leastUnique q.1 hj q.2.1 p q.2.2 m⟩

def vClimb (hl : M.Ordinal l) (φ : Formula) : Rule M where
  law _ := VNext M l φ
  describe := fun {_ E _ _ _} _ hf hj => D.vNextD (E.constant l) hf hj φ
  yield := fun _ _ _ _ => vNextExists hl φ _

end IU611.L
