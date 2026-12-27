import IU611Witness

/-! Simultaneously bounding counterexamples to each universal
subformula. Each closure point is specified by a membership formula. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}

def Bounds (M : Sets.{u}) [ZF M] (a b v : M.obj) : Formula → Prop
  | .imp φ ψ => Bounds M a b v φ ∧ Bounds M a b v ψ
  | .all φ => Probe M a φ b v (width (.all φ)) (env M.empty) ∧ Bounds M a b v φ
  | _ => True

omit z in
theorem D.trueH (E : Context M α) : D E (fun _ => True) :=
  D.congr (D.eq (E.constant M.empty) (E.constant M.empty)) (fun _ => iff_true_intro rfl)

theorem D.bounds {a b v : α → M.obj} (ha : E.V a) (hb : E.V b) (hv : E.V v) (φ : Formula) :
    D E (fun x => Bounds M (a x) (b x) (v x) φ) := by
  induction φ with
  | bot | mem | eq => exact D.trueH _
  | imp φ ψ ih jh => exact ih.and jh
  | all φ ih => exact (D.probe (s:=fun _ => env M.empty) ha hb hv (fun _ => E.constant _)
      φ (width (.all φ))).and ih

theorem boundsMono {φ : Formula} (sub : M.sub v w) (h : Bounds M a b v φ) :
    Bounds M a b w φ := by
  induction φ with
  | bot | mem | eq => trivial
  | imp φ ψ ih jh => exact ⟨ih h.1,jh h.2⟩
  | all φ ih => exact ⟨probeMono sub h.1,ih h.2⟩

theorem boundsExists (a b : M.obj) (φ : Formula) : ∃ i v, Level M a i v ∧ Bounds M a b v φ := by
  induction φ with
  | bot | mem | eq => exact ⟨_,_,levelZero a,True.intro⟩
  | imp φ ψ ih jh =>
    obtain ⟨i,t,ht,h⟩ := ih
    obtain ⟨j,v,hv,k⟩ := jh
    rcases compareSub ht.1 hv.1 with l|l
    · exact ⟨_,_,hv,boundsMono (ht.mono hv l) h,k⟩
    exact ⟨_,_,ht,h,boundsMono (hv.mono ht l) k⟩
  | all φ ih =>
    obtain ⟨i,t,ht,h⟩ := ih
    obtain ⟨j,v,hv,k⟩ := probeExists a b φ (env M.empty) (width (.all φ))
    rcases compareSub ht.1 hv.1 with l|l
    · exact ⟨_,_,hv,k,boundsMono (ht.mono hv l) h⟩
    exact ⟨_,_,ht,probeMono (hv.mono ht l) k,h⟩

def Roof (M : Sets.{u}) (l f i : M.obj) := ∀ x, M.mem x i ↔ M.mem x l ∨
  ∃ j y, M.atPair f j y ∧ M.Ordinal y ∧ M.mem x y

theorem D.roof {l f i : α → M.obj} (hl : E.V l) (hf : E.V f) (hi : E.V i) :
    D E (fun x => Roof M (l x) (f x) (i x)) := by unfold Roof;fo

variable {l : M.obj}

theorem roofExists (hl : M.Ordinal l) (f : M.obj) : ∃ i, M.Ordinal i ∧ Roof M l f i := by
  obtain ⟨b,hb⟩ := separate (M.sUnion (M.sUnion f))
    (P:=fun y => M.Ordinal y ∧ ∃ j, M.atPair f j y) (by fo)
  have eq y : M.mem y b ↔ M.Ordinal y ∧ ∃ j, M.atPair f j y := by
    rw [hb]
    apply and_iff_right_of_imp
    rintro ⟨_,j,hj⟩
    exact (z.union_spec ..).mpr ⟨M.pair j y,(z.union_spec ..).mpr
      ⟨_,hj,(z.pair_spec ..).mpr (.inr rfl)⟩,(z.pair_spec ..).mpr (.inr rfl)⟩
  have ho : Ordinals M (adjoin M l b) := by
    intro y hy
    rcases adjoinH.mp hy with hy|rfl
    · exact ((eq _).mp hy).1
    exact hl
  refine ⟨_,unionOrd ho,fun x => ?_⟩
  rw [z.union_spec]
  constructor
  · rintro ⟨y,hy,hx⟩
    rcases adjoinH.mp hy with hy|rfl
    · obtain ⟨h,j,k⟩ := (eq _).mp hy
      exact .inr ⟨_,_,k,h,hx⟩
    exact .inl hx
  rintro (h|⟨j,y,hj,hy,hx⟩)
  · exact ⟨_,adjoinH.mpr (.inr rfl),h⟩
  exact ⟨_,adjoinH.mpr (.inl ((eq _).mpr ⟨hy,_,hj⟩)),hx⟩

def Beyond (M : Sets.{u}) [ZF M] (a l : M.obj) (φ : Formula) (f j : M.obj) :=
  ∃ i b v, Roof M l f i ∧ Level M a i b ∧ Level M a j v ∧ M.mem i j ∧ Bounds M a b v φ

def Next (M : Sets.{u}) [ZF M] (a l : M.obj) (φ : Formula) (f j : M.obj) :=
  M.Ordinal j ∧ Beyond M a l φ f j ∧ ∀ k, M.mem k j → ¬ Beyond M a l φ f k

theorem D.beyond {a l f j : α → M.obj} (ha : E.V a) (hl : E.V l) (hf : E.V f) (hj : E.V j)
    (φ : Formula) : D E (fun x => Beyond M (a x) (l x) φ (f x) (j x)) := by
  unfold Beyond
  repeat' first | apply D.roof | apply D.bounds | levelStep

theorem D.nextD {a l f j : α → M.obj} (ha : E.V a) (hl : E.V l) (hf : E.V f) (hj : E.V j)
    (φ : Formula) : D E (fun x => Next M (a x) (l x) φ (f x) (j x)) := by
  unfold Next
  repeat' first | apply D.beyond | levelStep

theorem nextExists (a : M.obj) (hl : M.Ordinal l) (φ : Formula) (f : M.obj) :
    ∃ j, Next M a l φ f j ∧ ∀ k, Next M a l φ f k → k = j := by
  obtain ⟨i,hi,h⟩ := roofExists hl f
  obtain ⟨b,hb⟩ := levelExists a hi
  obtain ⟨j,v,hv,k⟩ := boundsExists a b φ
  have ex : ∃ j, M.Ordinal j ∧ Beyond M a l φ f j := by
    rcases compareSub (succOrdinal hi) hv.1 with e|e
    · exact ⟨_,hv.1,_,_,_,h,hb,hv,e i (succMem.mpr (.inr rfl)),k⟩
    obtain ⟨w,hw⟩ := levelExists a (succOrdinal hi)
    exact ⟨_,hw.1,_,_,_,h,hb,hw,succMem.mpr (.inr rfl),boundsMono (hv.mono hw e) k⟩
  have d : D (Context.base M) (Beyond M a l φ f) := by
    apply D.beyond <;> fo
  obtain ⟨j,hj,p,m⟩ := leastOrd d ex
  exact ⟨_,⟨hj,p,m⟩,fun _ q => leastUnique q.1 hj q.2.1 p q.2.2 m⟩

def climb (a : M.obj) (hl : M.Ordinal l) (φ : Formula) : Rule M where
  law _ := Next M a l φ
  describe := fun {_ E _ _ _} _ hf hj => D.nextD (E.constant a) (E.constant l) hf hj φ
  yield := fun _ _ _ _ => nextExists a hl φ _

end IU611.L
