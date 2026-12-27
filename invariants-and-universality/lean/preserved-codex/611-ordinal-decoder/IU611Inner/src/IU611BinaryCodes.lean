import IU611Products

/-! The domain of a code is a subset of ω, the relation a subset of
ω × ω, and the distinguished index a member of its domain. The graph
witnesses an actual isomorphism with a transitive set, hence certifies
well-foundedness and extensionality. -/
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
variable {r : M.obj}

theorem powerToCantor (hc : Cantor M c) : M.AtMost (M.power M.omega) c := by
  let R := fun x y => ∀ i, M.mem i M.omega → (M.mem i x ↔ M.atPair y i M.one)
  have dr : DefRel M R := by apply D.binary;unfold R;fo
  have ex (x) (_ : M.mem x (M.power M.omega)) : ∃ y, M.mem y c ∧ R x y := by
    let P := fun i t => (M.mem i x ∧ t = M.one) ∨ (¬ M.mem i x ∧ t = M.empty)
    have e (i) (_ : M.mem i M.omega) : ∃ t, M.mem t M.two ∧ P i t := by
      by_cases k : M.mem i x
      · exact ⟨_,succMem.mpr (.inr rfl),.inl ⟨k,rfl⟩⟩
      exact ⟨_,succMem.mpr (.inl (succMem.mpr (.inr rfl))),.inr ⟨k,rfl⟩⟩
    have un (i) (_ : M.mem i M.omega) (t u) (_ : M.mem t M.two) (_ : M.mem u M.two)
        (l : P i t) (m : P i u) : t = u := by
      rcases l with ⟨k,rfl⟩|⟨k,rfl⟩ <;> rcases m with ⟨h,rfl⟩|⟨h,rfl⟩
      · rfl
      · exact (h k).elim
      · exact (k h).elim
      rfl
    obtain ⟨y,hy,g⟩ := makeGraph (P:=P) (by apply D.binary;unfold P;fo) e un
    refine ⟨y,(hc _).mpr hy,fun i hi => ?_⟩
    rcases g i hi with ⟨k,h⟩|⟨k,h⟩
    · rw [←h];exact iff_of_true k (hy.2 _ hi).2
    exact iff_of_false k (fun z => nonzero _ ((val (graph hy) z).2.trans h))
  have un (x) (_ : M.mem x (M.power M.omega)) (y v) (hy : M.mem y c) (hv : M.mem v c)
      (l : R x y) (m : R x v) : y = v := by
    have fy := (hc _).mp hy
    have fv := (hc _).mp hv
    apply graphExt (graph fy) (graph fv)
    intro i hi
    have bit {u} (hu : M.mem u M.two) : u = M.empty ∨ u = M.one := by
      rcases succMem.mp hu with h|h
      · exact .inl ((succMem.mp h).resolve_left (z.empty_spec _))
      exact .inr h
    by_cases k : M.mem i x
    · exact (val (graph fy) ((l _ hi).mp k)).2.symm.trans (val (graph fv) ((m _ hi).mp k)).2
    have eq (f) (hf : M.Map f M.omega M.two) (h : R x f) : M.app f i = M.empty := by
      refine (bit (hf.2 _ hi).1).resolve_right fun e => k ((h _ hi).mpr ?_)
      rw [←e];exact (hf.2 _ hi).2
    exact (eq _ fy l).trans (eq _ fv m).symm
  obtain ⟨f,hf,k⟩ := makeGraph dr ex un
  refine ⟨_,hf,fun x y hx hy eq => z.ext _ _ (fun i => ?_)⟩
  by_cases hi : M.mem i M.omega
  · rw [k _ hx _ hi,k _ hy _ hi,eq]
  exact iff_of_false (fun h => hi ((z.power_spec ..).mp hx _ h))
    (fun h => hi ((z.power_spec ..).mp hy _ h))

def Reads (M : Sets.{u}) (p y : M.obj) :=
  ∃ d r i q f, q = M.ordered d r ∧ p = M.ordered q i ∧
    Presentation M d r f ∧ M.mem i d ∧ M.atPair f i y

theorem D.reads {p y : α → M.obj} (hp : E.V p) (hy : E.V y) :
    D E (fun x => Reads M (p x) (y x)) := by
  unfold Reads
  repeat' first | apply D.pres | foStep

theorem readsUnique (h : Reads M p x) (k : Reads M p y) : x = y := by
  obtain ⟨d,r,i,_,f,rfl,rfl,hf,_,e⟩ := h
  obtain ⟨d',r',i',_,g,rfl,eq,hg,_,l⟩ := k
  obtain ⟨eq',rfl⟩ := orderedEq.mp eq
  obtain ⟨rfl,rfl⟩ := orderedEq.mp eq'
  obtain rfl := foldUnique hf.2.2.1.wf hf.2.2.1 hg.2.2.1
  exact (val hf.2.2.1.1 e).2.trans (val hf.2.2.1.1 l).2.symm

theorem readsHC (h : Reads M p x) : HC M x := by
  obtain ⟨_,_,_,_,_,_,_,hf,hi,e⟩ := h
  rw [(val hf.2.2.1.1 e).2]
  exact hf.hc hi

theorem codeDomain (M : Sets.{u}) [Z : ZF M] :
    ∃ b, Small M b ∧ ∀ x, HC M x → ∃ p, M.mem p b ∧ Reads M p x := by
  obtain ⟨t,ht⟩ := productExists M.omega M.omega
  obtain ⟨u,hu⟩ := productExists (M.power M.omega) (M.power t)
  obtain ⟨b,hb⟩ := productExists u M.omega
  have count : M.AtMost t M.omega := countableSquare (subsetInj (subRefl _))
    (fun _ k => (ht _).mp k)
  refine ⟨_,smallProduct (smallProduct (subsetInj (subRefl _)) (powersMono count) hu)
    (omegaSmall M) hb,?_⟩
  rintro x ⟨v,hv,k⟩
  obtain ⟨d,r,f,hf,_,onto⟩ := present hv.2.1 k
  obtain ⟨i,hi,rfl⟩ := onto _ hv.1
  have sub : M.sub r t := by
    intro q hq
    obtain ⟨j,l,hj,hl,rfl⟩ := hf.2.1 q hq
    exact (ht _).mpr ⟨_,_,hf.1 _ hj,hf.1 _ hl,rfl⟩
  have e := (hu _).mpr ⟨_,_,(Z.power_spec ..).mpr hf.1,(Z.power_spec ..).mpr sub,rfl⟩
  exact ⟨_,(hb _).mpr ⟨_,_,e,hf.1 _ hi,rfl⟩,_,_,_,_,_,rfl,rfl,hf,hi,hf.2.2.1.1.2 _ hi⟩

end IU611.L
