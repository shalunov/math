import IU611ImageProducts

/-! Common universe of reals. The canonical witness is the actual
membership structure obtained at the base tc({P(C)}). -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M N : Sets.{u}} [zm : ZF M] [zn : ZF N]
variable (j : Inclusion N M)
variable {a b c d r f i x y t s : N.obj}

structure Shared (j : Inclusion N M) (c : N.obj) : Prop where
  cantor : Cantor N c
  same : Cantor M (j.up c)
  full : j.Full c
  ordinals : ∀ x, M.Ordinal x → ∃ i, N.Ordinal i ∧ j.up i = x

theorem canonical {C T : M.obj} (hc : Cantor M C) (h : TC M (M.power C) T) :
    ∃ c, Shared (inc h.2.1) c ∧ (inc h.2.1).up c = C := by
  haveI := modelZF h.2.1
  let n := model h.2.1
  let l := inc h.2.1
  have hp : Inner M T (M.power C) := ⟨_,_,levelZero T,h.1⟩
  let c : n.obj := ⟨C,hp.down h.2.1 ((zm.power_spec ..).mpr (subRefl _))⟩
  refine ⟨c,⟨fun x => ?_,hc,?_,?_⟩,rfl⟩
  · exact (hc (l.up x)).trans (innerMap h.2.1 x n.omega n.two).symm
  · intro u sub
    exact ⟨⟨_,hp.down h.2.1 ((zm.power_spec ..).mpr sub)⟩,rfl⟩
  intro x hx
  let i : n.obj := ⟨x,innerOrdinal h.2.1 hx⟩
  exact ⟨i,(innerOrdinalIff h.2.1 i).mp hx,rfl⟩

variable {j}

theorem Shared.naturals (h : Shared j c) : j.Full N.omega := j.fullOmega h.cantor h.same

theorem Shared.relation (h : Shared j c) (ha : RealImage N c a) (hb : RealImage N c b)
    {R : M.obj} (hr : ∀ t, M.mem t R → ∃ x y, M.mem x (j.up a) ∧ M.mem y (j.up b) ∧
      t = M.ordered x y) : ∃ r, j.up r = R := by
  obtain ⟨_,ht⟩ := productExists a b
  exact imageFull j (ha.product hb h.cantor ht) h.full _ (fun _ k => (productUp j ht _).mpr (hr _ k))

theorem Shared.function (h : Shared j c) (ha : RealImage N c a) (hb : RealImage N c b)
    {F : M.obj} (hf : M.Map F (j.up a) (j.up b)) : ∃ f, N.Map f a b ∧ j.up f = F := by
  have p (t) (ht : M.mem t F) : ∃ x y, M.mem x (j.up a) ∧ M.mem y (j.up b) ∧
      t = M.ordered x y := by
    obtain ⟨x,hx,rfl⟩ := hf.1 _ ht
    exact ⟨_,_,hx,(hf.2 _ hx).1,rfl⟩
  obtain ⟨f,rfl⟩ := h.relation ha hb p
  exact ⟨_,j.mapDown hf,rfl⟩

theorem Shared.stream (h : Shared j c) {X : M.obj} (hx : Baire M X) :
    ∃ x, Baire N x ∧ j.up x = X := by
  unfold Baire at hx
  rw [←j.omega] at hx
  have k := (omegaSmall N).real h.cantor
  exact h.function k k hx

theorem Shared.space (h : Shared j c) (hb : Space N b) : Space M (j.up b) := by
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hx
    unfold Baire;rw [←j.omega]
    exact j.mapUp ((hb _).mp hi)
  intro hx
  obtain ⟨i,hi,rfl⟩ := h.stream hx
  exact j.mem.mpr ((hb _).mpr hi)

theorem Shared.family (h : Shared j c) {S : M.obj} (hs : SubHC M S) :
    ∃ s, SubHC N s ∧ j.up s = S := subHCDown j h.cantor h.same h.full hs

theorem Shared.quotient (h : Shared j c) (hs : SubHC N s) {Q : M.obj}
    (hq : Quotient M (j.up c) Q) (ne : ¬ M.AtMost Q (j.up s)) :
    ∃ q, Quotient N c q ∧ j.up q = Q ∧ ¬ N.AtMost q s ∧ RealImage N c s := by
  obtain ⟨_,q,_,hc,k,_⟩ := setsExist N
  have eq := zn.ext _ _ (fun i => (hc i).trans (h.cantor i).symm)
  subst_vars
  exact ⟨_,k,zm.ext _ _ (fun x => (j.quotientUp h.cantor k x).trans (hq x).symm),
    j.noInjectionDown h.cantor k hq ne,subHCRealImage h.cantor hs⟩

end IU611.L
