import IU611TruthAgreement

/-! Every internal formula has an internally finite support. There is
no assumption that all stacks in the ambient model are inner stacks. -/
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

def Agree (M : Sets.{u}) (n s t : M.obj) :=
  ∀ i x y, M.mem i n → M.atPair s i x → M.atPair t i y → x = y

def Supports (M : Sets.{u}) (b v n : M.obj) :=
  ∀ s t, M.mem s b → M.mem t b → Agree M n s t → (M.mem s v ↔ M.mem t v)

theorem D.agree {n s t : α → M.obj} (hn : E.V n) (hs : E.V s) (ht : E.V t) :
    D E (fun x => Agree M (n x) (s x) (t x)) := by unfold Agree;fo

theorem D.supports {b v n : α → M.obj} (hb : E.V b) (hv : E.V v) (hn : E.V n) :
    D E (fun x => Supports M (b x) (v x) (n x)) := by
  unfold Supports
  repeat' first | apply D.agree | foStep

omit z in
theorem Agree.symm (h : Agree M n s t) : Agree M n t s := fun _ _ _ l e k => (h _ _ _ l k e).symm

omit z in
theorem Agree.weaken (h : Agree M n s t) (k : M.sub i n) : Agree M i s t :=
  fun _ _ _ l => h _ _ _ (k _ l)

theorem agreeIff (ms : M.Map s M.omega a) (mt : M.Map t M.omega a) (hn : M.mem n M.omega) :
    Agree M n s t ↔ ∀ i, M.mem i n → M.app s i = M.app t i := by
  constructor
  · intro h i hi
    have k := omegaTrans M _ hn _ hi
    exact h _ _ _ hi (ms.2 _ k).2 (mt.2 _ k).2
  intro h i x y hi e l
  rw [(val (graph ms) e).2,(val (graph mt) l).2,h _ hi]

theorem Agree.push (h : Agree M n s t) (hn : M.mem n M.omega) (ms : M.Map s M.omega a)
    (mt : M.Map t M.omega a) (mv : M.Map v M.omega a) (mw : M.Map w M.omega a)
    (p : Pushes M x s v) (q : Pushes M x t w) : Agree M n v w := by
  apply (agreeIff mv mw hn).mpr
  intro i hi
  rcases pred (omegaTrans M _ hn _ hi) with rfl|⟨j,hj,rfl⟩
  · rw [p.zero mv,q.zero mw]
  have l := (natOrdinal hn).1 _ hi _ (succMem.mpr (.inr rfl))
  rw [p.next ms mv hj,q.next mt mw hj,(agreeIff ms mt hn).mp h _ l]

theorem commonNat (hi : M.mem i M.omega) (hj : M.mem j M.omega) :
    ∃ n, M.mem n M.omega ∧ M.mem i n ∧ M.mem j n := by
  rcases ordinalCompare (natOrdinal hi) (natOrdinal hj) with rfl|l|l
  · exact ⟨_,z.infinity.1.2 _ hi,succMem.mpr (.inr rfl),succMem.mpr (.inr rfl)⟩
  · exact ⟨_,z.infinity.1.2 _ hj,succMem.mpr (.inl l),succMem.mpr (.inr rfl)⟩
  exact ⟨_,z.infinity.1.2 _ hi,succMem.mpr (.inr rfl),succMem.mpr (.inl l)⟩

theorem Atom.support (hb : Stacks M a b) (h : Atom M b p v) :
    ∃ n, M.mem n M.omega ∧ Supports M b v n := by
  rcases h with ⟨_,rfl⟩|⟨i,j,hi,hj,k⟩
  · exact ⟨_,z.infinity.1.1,fun _ _ _ _ _ => iff_of_false (z.empty_spec _) (z.empty_spec _)⟩
  obtain ⟨n,hn,l,m⟩ := commonNat hi hj
  refine ⟨_,hn,fun s t hs ht w => ?_⟩
  have ms := (hb _).mp hs
  have mt := (hb _).mp ht
  have eq (u x) (hu : M.mem u M.omega) (q : M.mem u n) :
      M.atPair s u x ↔ M.atPair t u x := by
    have e := (agreeIff ms mt hn).mp w u q
    constructor
    · intro a
      rw [(val (graph ms) a).2,e]
      exact (mt.2 _ hu).2
    intro a
    rw [(val (graph mt) a).2,←e]
    exact (ms.2 _ hu).2
  rcases k with ⟨_,e⟩|⟨_,e⟩
  · rw [e,e,and_iff_right hs,and_iff_right ht]
    exact exists_congr fun x => and_congr (eq _ x hi l) (eq _ x hj m)
  rw [e,e,and_iff_right hs,and_iff_right ht]
  exact exists_congr fun x => exists_congr fun y =>
    and_congr (eq _ x hi l) (and_congr (eq _ y hj m) Iff.rfl)

theorem Supports.bind (hb : Stacks M a b) (hn : M.mem n M.omega)
    (h : Supports M b v n) (k : ForallN M a b p w q v) : Supports M b w n := by
  have aux (s t) (hs : M.mem s b) (ht : M.mem t b) (l : Agree M n s t)
      (e : M.mem s w) : M.mem t w := by
    refine (k.2 _).mpr ⟨ht,fun x hx u hu pu => ?_⟩
    have ms := (hb _).mp hs
    obtain ⟨r,mr,pr⟩ := prepend ms hx
    have hr := (hb _).mpr mr
    exact (h _ _ hr hu (l.push hn ms ((hb _).mp ht) mr ((hb _).mp hu) pr pu)).mp
      (((k.2 _).mp e).2 _ hx _ hr pr)
  exact fun _ _ hs ht e => ⟨aux _ _ hs ht e,aux _ _ ht hs e.symm⟩

theorem Derives.support (hb : Stacks M a b) (h : Derives M a b p v) :
    ∃ n, M.mem n M.omega ∧ Supports M b v n := by
  let R := fun (_ : M.obj) v => ∃ n, M.mem n M.omega ∧ Supports M b v n
  have d : DefRel M R := by apply D.binary;unfold R;repeat' first | apply D.supports | foStep
  apply h.induction d
  intro u i j e ih
  rcases e with k|⟨_,_,_,_,k,l,_,m⟩|⟨_,_,k,g⟩
  · exact k.support hb
  · obtain ⟨_,h₁,s₁⟩ := ih _ _ k
    obtain ⟨_,h₂,s₂⟩ := ih _ _ l
    obtain ⟨n,hn,a₁,a₂⟩ := commonNat h₁ h₂
    refine ⟨n,hn,fun s t hs ht eq => ?_⟩
    rw [m,m,and_iff_right hs,and_iff_right ht]
    exact imp_congr (s₁ _ _ hs ht (eq.weaken ((natOrdinal hn).1 _ a₁)))
      (s₂ _ _ hs ht (eq.weaken ((natOrdinal hn).1 _ a₂)))
  obtain ⟨_,hn,s⟩ := ih _ _ k
  exact ⟨_,hn,Supports.bind hb hn s g⟩

end IU611.L
