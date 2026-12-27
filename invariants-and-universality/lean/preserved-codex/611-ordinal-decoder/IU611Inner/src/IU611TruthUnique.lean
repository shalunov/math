import IU611TruthClosure

/-! Uniqueness of internal truth sets, without any external induction on
nonstandard formula codes. -/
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
variable {u r : M.obj}

theorem notOneTwo (M : Sets.{u}) [Z : ZF M] : M.two ≠ M.one :=
  fun e => irreflexive M.one (Eq.mp (congrArg (M.mem M.one) e) (show M.mem M.one M.two from succMem.mpr (.inr rfl)))

theorem notThreeTwo (M : Sets.{u}) [Z : ZF M] : M.succ M.two ≠ M.two :=
  fun e => irreflexive M.two (Eq.mp (congrArg (M.mem M.two) e) (show M.mem M.two (M.succ M.two) from succMem.mpr (.inr rfl)))

theorem notThreeOne (M : Sets.{u}) [Z : ZF M] : M.succ M.two ≠ M.one :=
  fun e => irreflexive M.one (Eq.mp (congrArg (M.mem M.one) e) (show M.mem M.one (M.succ M.two) from
    succMem.mpr (.inl (succMem.mpr (.inr rfl)))))

theorem Atom.notImpl (h : Atom M b p v) (q : Node M p M.two i j) : False :=
  (h.tags q).elim (nonzero _) (notOneTwo M)

theorem Atom.notAll (h : Atom M b p v) (q : Node M p (M.succ M.two) i j) : False :=
  (h.tags q).elim (nonzero _) (notThreeOne M)

theorem Derives.unique (h : Derives M a b p v) (k : Derives M a b p w) : v = w := by
  let U := fun q y => ∀ z, Derives M a b q z → y = z
  have d : DefRel M U := by apply D.binary;unfold U;repeat' first | apply D.derives | foStep
  suffices q : U p v from q _ k
  apply h.induction d
  intro t i j hi ih y hy
  obtain ⟨u,hu,all⟩ := hy.invert
  rcases hi with l|⟨q,v,r,w,vq,wr,g,o⟩|⟨q,v,vq,g,o⟩ <;>
    rcases hu with l'|⟨q',v',r',w',vq',wr',g',o'⟩|⟨q',v',vq',g',o'⟩
  · exact l.unique l'
  · exact (l.notImpl g').elim
  · exact (l.notAll g').elim
  · exact (l'.notImpl g).elim
  · obtain ⟨_,rfl,rfl⟩ := g.inj g'
    obtain rfl := ih _ _ vq _ (all _ _ vq')
    obtain rfl := ih _ _ wr _ (all _ _ wr')
    exact z.ext _ _ (fun x => (o x).trans (o' x).symm)
  · exact (notThreeTwo M (g'.inj g).1).elim
  · exact (l'.notAll g).elim
  · exact (notThreeTwo M (g.inj g').1).elim
  obtain ⟨_,rfl,_⟩ := g.inj g'
  obtain rfl := ih _ _ vq _ (all _ _ vq')
  exact z.ext _ _ (fun x => (o x).trans (o' x).symm)

theorem internalTruth (hb : Stacks M a b) (φ : Formula) (h : Derives M a b (code M φ) v) :
    ∀ s, M.mem s v ↔ M.mem s b ∧ Holds M (fun x => M.mem x a) (stackView M s) φ := by
  obtain ⟨_,hv,k⟩ := satisfies hb φ
  rw [h.unique hv]
  exact k

end IU611.L
