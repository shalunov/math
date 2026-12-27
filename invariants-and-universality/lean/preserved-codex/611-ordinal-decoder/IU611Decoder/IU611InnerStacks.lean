import IU611FiniteCoordinates

/-! Approximate a stack to any internally finite length by an inner
stack. This construction is independent of the size of the set stage. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable {N : Sets.{u}} [zm : ZF M] [zn : ZF N] {j : Inclusion N M}
variable {a b c d i n p q r s t v w x y : N.obj}
variable {A B C F G I K P Q R S T V W X Y : M.obj}

theorem updateStack (m : N.Map s N.omega a) (hx : N.mem x a) (i : N.obj) :
    ∃ t, N.Map t N.omega a ∧ ∀ k, N.mem k N.omega →
      (k = i → N.app t k = x) ∧ (k ≠ i → N.app t k = N.app s k) := by
  let R := fun k y => (k = i ∧ y = x) ∨ (k ≠ i ∧ N.atPair s k y)
  have d : DefRel N R := by apply D.binary;unfold R;fo
  have ex (k) (hk : N.mem k N.omega) : ∃ y, N.mem y a ∧ R k y := by
    by_cases e : k = i
    · exact ⟨_,hx,.inl ⟨e,rfl⟩⟩
    exact ⟨_,(m.2 _ hk).1,.inr ⟨e,(m.2 _ hk).2⟩⟩
  have un (k) (_ : N.mem k N.omega) (y t) (_ : N.mem y a) (_ : N.mem t a)
      (v : R k y) (w : R k t) : y = t := by
    rcases v with ⟨e,rfl⟩|⟨e,l⟩ <;> rcases w with ⟨g,rfl⟩|⟨g,h⟩
    · rfl
    · exact (g e).elim
    · exact (e g).elim
    exact (val (graph m) l).2.trans (val (graph m) h).2.symm
  obtain ⟨_,h,e⟩ := makeGraph d ex un
  refine ⟨_,h,fun k hk => ?_⟩
  rcases e _ hk with ⟨l,p⟩|⟨l,p⟩
  · exact ⟨fun _ => p,fun g => (g l).elim⟩
  exact ⟨fun g => (l g).elim,fun _ => (val (graph m) p).2⟩

theorem innerStacks (hb : Stacks N a b) (ms : M.Map S M.omega (j.up a))
    (hn : M.mem I M.omega) : ∃ t, N.mem t b ∧ Agree M I S (j.up t) := by
  let P := fun i => ∃ t, M.mem t (j.up b) ∧ Agree M i S t
  have d : DefPred M P := by
    apply D.unary;unfold P;repeat' first | apply D.agree | foStep
  suffices p : P I by
    obtain ⟨t,ht,e⟩ := p
    obtain ⟨_,l,rfl⟩ := (j.members ..).mp ht
    exact ⟨_,l,e⟩
  refine induct d ?_ ?_ _ hn
  · obtain ⟨_,hx,_⟩ := (j.members ..).mp (ms.2 _ zm.infinity.1.1).1
    obtain ⟨_,h⟩ := constStack hx
    exact ⟨_,j.mem.mpr ((hb _).mpr h),fun _ _ _ l => (zm.empty_spec _ l).elim⟩
  rintro i hi ⟨t,ht,e⟩
  obtain ⟨k,hk,rfl⟩ := natDown hi j
  obtain ⟨u,hu,rfl⟩ := (j.members ..).mp ht
  obtain ⟨x,hx,eq⟩ := (j.members ..).mp (ms.2 _ hi).1
  have mu := (hb _).mp hu
  obtain ⟨v,mv,g⟩ := updateStack mu hx k
  have mu' := j.mapUp mu
  have mv' := j.mapUp mv
  rw [j.omega] at mu' mv'
  refine ⟨_,j.mem.mpr ((hb _).mpr mv),(agreeIff ms mv' (zm.infinity.1.2 _ hi)).mpr ?_⟩
  intro p hp
  rcases succMem.mp hp with l|rfl
  · obtain ⟨n,hk',rfl⟩ := (j.members ..).mp l
    have h := omegaTrans N _ hk _ hk'
    have ne : n ≠ k := fun e => irreflexive _ (e ▸ hk')
    rw [(agreeIff ms mu' hi).mp e _ l,j.evaluate (graph mu) h,j.evaluate (graph mv) h,
      (g _ h).2 ne]
  rw [j.evaluate (graph mv) hk,(g _ hk).1 rfl,eq]

theorem Slice.switch (hb : Stacks M A B) (h : Slice M A B S V W)
    (hs : M.mem S B) (ht : M.mem T B) (hn : M.mem I M.omega)
    (su : Supports M B V I) (e : Agree M I S T) : Slice M A B T V W := by
  intro x
  rw [h]
  apply and_congr_right
  intro hx
  have ms := (hb _).mp hs
  have mt := (hb _).mp ht
  constructor
  · rintro ⟨r,hr,p,g⟩
    obtain ⟨u,mu,q⟩ := prepend mt hx
    have hu := (hb _).mpr mu
    exact ⟨_,hu,q,(su _ _ hr hu (e.push hn ms mt ((hb _).mp hr) mu p q)).mp g⟩
  rintro ⟨r,hr,p,g⟩
  obtain ⟨u,mu,q⟩ := prepend ms hx
  have hu := (hb _).mpr mu
  exact ⟨_,hu,q,(su _ _ hu hr (e.push hn ms mt mu ((hb _).mp hr) q p)).mpr g⟩

end IU611.L
