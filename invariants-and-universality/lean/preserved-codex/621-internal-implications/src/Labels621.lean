import Bridge621
open IU16410
namespace IU621
universe u

/-- A tag has a single position. Natural tags use odd positions,
and the remaining ordinals keep their original positions. -/
def TagAt (M : Sets.{u}) (i z : M.obj) : Prop :=
  (M.mem i M.omega ∧ ∃ w, Twice M i w ∧ z = M.succ w) ∨
  (¬ M.mem i M.omega ∧ z = i)

def DigitAt (M : Sets.{u}) (x z : M.obj) : Prop :=
  ∃ n, M.mem n M.omega ∧ M.mem n x ∧ Twice M n z

def Label (M : Sets.{u}) (i x v : M.obj) : Prop :=
  ∀ z, M.mem z v ↔ TagAt M i z ∨ DigitAt M x z

variable {M : Sets.{u}} {k i j x y v w z n d p S E q : M.obj}

theorem ZF.tagAtDef (h : ZF M) : D2 M (TagAt M) := by
  intro C i z hi hz
  unfold TagAt
  have f := Ctx.mem hi (C.const M.omega)
  refine Ctx.disj (Ctx.conj f ?_) (Ctx.conj (Ctx.neg f) (Ctx.eq hz hi))
  apply Ctx.ex
  exact Ctx.conj (h.twiceDef _ _ _ (Ctx.lift hi) C.head)
    (h.succDef _ _ _ C.head (Ctx.lift hz))

theorem ZF.digitAtDef (h : ZF M) : D2 M (DigitAt M) := by
  intro C x z hx hz
  unfold DigitAt
  apply Ctx.ex
  exact Ctx.conj (Ctx.mem C.head (Ctx.const _ _))
    (Ctx.conj (Ctx.mem C.head (Ctx.lift hx)) (h.twiceDef _ _ _ C.head (Ctx.lift hz)))

theorem ZF.labelDef (h : ZF M) : D3 M (Label M) := by
  intro C i x v hi hx hv
  unfold Label
  apply Ctx.all
  exact Ctx.iff (Ctx.mem C.head (Ctx.lift hv)) (Ctx.disj
    (h.tagAtDef _ _ _ (Ctx.lift hi) C.head) (h.digitAtDef _ _ _ (Ctx.lift hx) C.head))

theorem ZF.tagExists (h : ZF M) (i : M.obj) : ∃ z, TagAt M i z := by
  by_cases hi : M.mem i M.omega
  · obtain ⟨w,_,tw⟩ := h.twiceTotal _ hi
    exact ⟨_,.inl ⟨hi,w,tw,rfl⟩⟩
  · exact ⟨i,.inr ⟨hi,rfl⟩⟩

theorem TagAt.det (u : TagAt M i z) (h : ZF M) (v : TagAt M j z) : i = j := by
  rcases u with ⟨hi,w,tw,rfl⟩|⟨hi,rfl⟩
  · rcases v with ⟨_,t,tt,e⟩|⟨hj,e⟩
    · exact (h.twiceCompare hi tw tt).1.mpr (h.succInj e)
    · exact (hj (e ▸ h.next (h.twiceMem hi tw))).elim
  · rcases v with ⟨hj,t,tt,e⟩|⟨_,e⟩
    · exact (hi (e.symm ▸ h.next (h.twiceMem hj tt))).elim
    · exact e

theorem TagAt.notDigit (u : TagAt M i z) (h : ZF M) (d : DigitAt M x z) : False := by
  obtain ⟨_,hn,_,tz⟩ := d
  rcases u with ⟨_,_,tw,rfl⟩|⟨hi,rfl⟩
  · exact (h.twiceCompare hn tz tw).2 rfl
  · exact hi (h.twiceMem hn tz)

theorem Label.det (a : Label M i x v) (h : ZF M) (b : Label M j y v)
    (hx : M.mem x (Cantor M)) (hy : M.mem y (Cantor M)) : i = j ∧ x = y := by
  obtain ⟨p,tp⟩ := h.tagExists i
  have tj := ((b _).mp ((a _).mpr (.inl tp))).resolve_right (tp.notDigit h)
  refine ⟨tp.det h tj,h.ext _ _ ?_⟩
  have read {l u r n} (e : Label M l u v) (hn : M.mem n M.omega) (t : Twice M n r)
      (d : DigitAt M x r ∨ DigitAt M y r) (p : M.mem r v) : M.mem n u := by
    obtain ⟨j,_,hj,tw⟩ := ((e _).mp p).resolve_left
      (fun m => d.elim (m.notDigit h) (m.notDigit h))
    exact ((h.twiceCompare hn t tw).1.mpr rfl).symm ▸ hj
  intro n
  constructor
  · intro hn
    have nm := (h.power _ _).mp hx _ hn
    obtain ⟨r,_,t⟩ := h.twiceTotal n nm
    have d : DigitAt M x r := ⟨n,nm,hn,t⟩
    exact read b nm t (.inl d) ((a _).mpr (.inr d))
  · intro hn
    have nm := (h.power _ _).mp hy _ hn
    obtain ⟨r,_,t⟩ := h.twiceTotal n nm
    have d : DigitAt M y r := ⟨n,nm,hn,t⟩
    exact read a nm t (.inr d) ((b _).mpr (.inr d))

theorem ZF.labelMap (h : ZF M) (hp : Product M k (Cantor M) p)
    (sub : M.sub k d) (nat : M.sub M.omega d) :
    ∃ f, M.Map f p (M.power d) ∧ M.InjOn f p ∧
      ∀ i x, M.atPair p i x → Label M i x (M.app f (M.ordered i x)) := by
  let R := fun t v => ∃ i x, t = M.ordered i x ∧ Label M i x v
  have dr : D2 M R := by
    intro C t v ht hv
    unfold R
    apply Ctx.ex
    apply Ctx.ex
    have i := Ctx.lift C.head
    have x := C.next.head
    exact Ctx.conj (Ctx.orderedEq h (Ctx.lift (Ctx.lift ht)) i x)
      (h.labelDef _ _ _ _ i x (Ctx.lift (Ctx.lift hv)))
  obtain ⟨f,mf,ev⟩ := h.graph p (M.power d) dr (by
    intro t ht
    obtain ⟨i,x,hi,_,rfl⟩ := (hp t).mp ht
    have dp : D1 M (fun z => TagAt M i z ∨ DigitAt M x z) := fun C _ hz =>
      Ctx.disj (h.tagAtDef _ _ _ (C.const _) hz) (h.digitAtDef _ _ _ (C.const _) hz)
    obtain ⟨v,hv⟩ := h.sep d dp
    have lab : Label M i x v := by
      intro z
      refine (hv z).trans ⟨And.right,fun u => ⟨?_,u⟩⟩
      rcases u with (⟨e,_,tw,rfl⟩|⟨_,rfl⟩)|⟨_,hn,_,tw⟩
      · exact nat _ (h.next (h.twiceMem e tw))
      · exact sub _ hi
      · exact nat _ (h.twiceMem hn tw)
    refine ⟨v,(h.power _ _).mpr (fun _ e => ((hv _).mp e).1),⟨i,x,rfl,lab⟩,?_⟩
    rintro w _ ⟨_,_,eq,e⟩
    obtain ⟨rfl,rfl⟩ := h.ordered_inj eq
    exact h.ext _ _ (fun z => (e z).trans (lab z).symm))
  have rule (i x) (hi : M.atPair p i x) : Label M i x (M.app f (M.ordered i x)) := by
    obtain ⟨_,_,e,t⟩ := ev _ hi
    obtain ⟨rfl,rfl⟩ := h.ordered_inj e
    exact t
  refine ⟨f,mf,?_,rule⟩
  intro a b ha hb e
  obtain ⟨i,x,_,hx,rfl⟩ := (hp _).mp ha
  obtain ⟨j,y,_,hy,rfl⟩ := (hp _).mp hb
  have eq := rule _ _ ha
  rw [e] at eq
  obtain ⟨rfl,rfl⟩ := eq.det h (rule _ _ hb) hx hy
  rfl

section
variable [iu : IU611.ZF M]

theorem labelBound (hk : M.Ordinal k) :
    ∃ d, M.Ordinal d ∧ M.sub k d ∧ M.sub M.omega d := by
  have h := from611 M
  rcases IU611.ordinalCompare hk h.omegaOrd with rfl|lt|gt
  · exact ⟨_,h.omegaOrd,fun _ e => e,fun _ e => e⟩
  · exact ⟨_,h.omegaOrd,h.omegaTrans _ lt,fun _ e => e⟩
  · exact ⟨_,hk,fun _ e => e,hk.1 _ gt⟩

theorem noTaggedProduct (ad : IU611.AD M) (Q : QuotientZero M q)
    (hk : M.Ordinal k) (hp : Product M k (Cantor M) p) : ¬ M.AtMost q p := by
  have h := from611 M
  obtain ⟨d,od,ks,ns⟩ := labelBound hk
  obtain ⟨f,mf,fi,_⟩ := h.labelMap hp ks ns
  exact fun e => noPower ad Q od (h.trans e ⟨f,mf,fi⟩)

/-- Printed (5) ⇒ (2) in ZF + AD. The moving map has no tag constraint. -/
theorem Rows.movingAD (hr : Rows M k E) (ad : IU611.AD M) (Q : QuotientZero M q)
    (hs : Family M k E S) (hd : Tagged M k E (Cantor M) d)
    (hp : Product M k (Cantor M) p) (move : M.AtMost d p) : ¬ M.AtMost q S := by
  have h := from611 M
  obtain ⟨_,j,_,mj,ji,_⟩ := hr.split h hs hd
  exact fun e => noTaggedProduct ad Q hr.ordinal hp (h.trans (h.trans e ⟨j,mj,ji⟩) move)

end
end IU621
