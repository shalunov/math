import Play621
open IU16410
namespace IU621.Board
universe u
variable {M : Sets.{u}} [iu : IU611.ZF M] {b : Board M} {x y z A i f : M.obj}
local infixl:80 " ◃ " => IU611.get M

theorem payoff (b : Board M) (A : M.obj) :
    ∃ r, IU611.Square M r b.B ∧ ∀ x y, M.mem x b.B → M.mem y b.B →
      (M.atPair r x y ↔ b.Pays A x y) := by
  have h := from611 M
  let P := fun t => ∃ x y, M.mem x b.B ∧ M.mem y b.B ∧ t = M.ordered x y ∧ b.Pays A x y
  have d : D1 M P := by
    intro C t v
    unfold P
    apply Ctx.ex
    apply Ctx.ex
    have a := Ctx.lift C.head
    have w := C.next.head
    exact Ctx.conj (Ctx.mem a (Ctx.const _ _)) (Ctx.conj (Ctx.mem w (Ctx.const _ _))
      (Ctx.conj (Ctx.orderedEq h (Ctx.lift (Ctx.lift v)) a w) (b.paysDef A _ _ _ a w)))
  obtain ⟨r,hr⟩ := h.sep (box M b.B b.B) d
  refine ⟨r,?_,?_⟩
  · intro t ht
    obtain ⟨_,x,y,hx,hy,e,_⟩ := (hr _).mp ht
    exact ⟨x,y,hx,hy,e⟩
  · intro x y hx hy
    refine ⟨?_,fun e => (hr _).mpr ⟨h.in_box hx hy,x,y,hx,hy,rfl,e⟩⟩
    intro e
    obtain ⟨_,a,d,_,_,u,w⟩ := (hr _).mp e
    obtain ⟨rfl,rfl⟩ := h.ordered_inj u
    exact w

theorem reply (lose : ¬ b.Pays A x y) (hi : M.mem i M.omega)
    (hz : M.mem z (Cantor M)) (p : b.Both x y (M.succ i) i z) :
    ∃ w, M.mem w (Cantor M) ∧ b.Both x y (M.succ i) (M.succ i) w := by
  have h := from611 M
  apply Classical.byContradiction
  intro no
  apply lose
  constructor
  · intro j hj test
    rcases h.omegaOrd.2.2 _ _ hj hi with rfl|e|e
    · exact ⟨z,hz,p⟩
    · exact ⟨z,hz,p.1.sub (fun _ g => h.succMem.mpr (.inl ((h.succMem.mp g).elim
        (fun l => h.natTrans hi _ e _ l) (fun t => t ▸ e)))),p.2.sub (h.natTrans hi _ e)⟩
    · obtain ⟨w,hw,v,u⟩ := test
      have sub : M.sub (M.succ i) j := fun _ g => (h.succMem.mp g).elim
        (fun l => h.natTrans hj _ e _ l) (fun t => t ▸ e)
      exact (no ⟨w,hw,v.sub sub,u.sub sub⟩).elim
  · intro w hw t
    have sub := h.omegaTrans _ (h.next hi)
    exact (no ⟨w,hw,t.1.sub sub,t.2.sub sub⟩).elim

theorem last (lose : ¬ b.Pays A x y) (hz : M.mem z (Cantor M))
    (p : b.Both x y M.omega M.omega z) (long : ∀ i, M.mem i M.omega → M.mem i (b.N ◃ (x ◃ i))) :
    ¬ M.mem z A := by
  have h := from611 M
  intro e
  apply lose
  refine ⟨fun i hi _ => ⟨z,hz,p.1.sub (h.omegaTrans _ (h.next hi)),p.2.sub (h.omegaTrans _ hi)⟩,?_⟩
  intro w hw t
  have eq : z = w := h.realExt hz hw fun i hi =>
    ((p.1 _ hi).rev.chain (t.1 _ hi)) _ (long i hi)
  exact eq ▸ e

theorem game (b : Board M) (ad : IU611.AD M) (A : M.obj) :
    (∃ f, b.Strategy true A f ∧ ∃ u n, M.mem u (Cantor M) ∧ M.mem n M.omega ∧
      ∀ x z, M.mem x b.B → Near M u n z → b.Safe true f x M.empty z) ∨
    ∃ f, b.Strategy false A f := by
  have h := from611 M
  obtain ⟨r,sq,e⟩ := b.payoff A
  rcases ad b.B b.space r sq with ⟨f,mf,cf,win⟩|⟨f,mf,cf,win⟩
  · have won (x) (hx : M.mem x b.B) : b.Pays A (f ◃ x) x := by
      rw [IU611.getMap mf hx]
      exact (e _ _ (mf.2 _ hx).1 hx).mp (win _ hx)
    have st : b.Strategy true A f := by
      refine ⟨mf,cf,?_,?_⟩
      · rintro x i hx hi ⟨z,hz,a,d⟩
        obtain ⟨w,hw,u,v⟩ := (won _ hx).1 _ (h.next hi) ⟨z,hz,d,a⟩
        exact ⟨w,hw,v,u⟩
      · exact fun _ _ hx hz p _ => iff_of_true ((won _ hx).2 _ hz ⟨p.2,p.1⟩) rfl
    obtain ⟨a,ha⟩ := IU611.zeroStream b.space
    obtain ⟨u,hu,first,_⟩ := (won _ ha).1 _ h.zero ⟨_,h.emptyReal,
      fun _ t => (h.empty _ t).elim,fun _ t => (h.empty _ t).elim⟩
    obtain ⟨n,hn,loc⟩ := b.playsLocal (IU611.getVal mf ha) (h.next h.zero)
    refine .inl ⟨f,st,u,n,hu,hn,?_⟩
    intro x z hx uz
    exact st.move ha hx h.zero (fun _ t => (h.empty _ t).elim)
      ⟨fun _ t => (h.empty _ t).elim,(loc _ _ uz).mp first⟩
  · have lost (x) (hx : M.mem x b.B) : ¬ b.Pays A x (f ◃ x) := by
      rw [IU611.getMap mf hx]
      exact fun v => win _ hx ((e _ _ hx (mf.2 _ hx).1).mpr v)
    refine .inr ⟨f,mf,cf,?_,?_⟩
    · rintro x i hx hi ⟨z,hz,t⟩
      exact reply (lost _ hx) hi hz t
    · exact fun _ _ hx hz t l => iff_of_false (last (lost _ hx) hz t l) Bool.false_ne_true

end IU621.Board
