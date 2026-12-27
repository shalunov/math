import IU611Transfer

/-! The no-injection premise descends through any transitive inclusion
with the same Cantor space. The assignment goes up through that same
inclusion. A general preimage argument for shared sets is also given. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u v
variable {N : Sets.{u}} {M : Sets.{v}} [zn : ZF N] [zm : ZF M]
namespace Inclusion
variable (j : Inclusion N M) {a b f x y t r s : N.obj}

theorem fullOfSurjection (full : j.Full a) (hf : N.Map f a b) (onto : N.Onto f a b) :
    j.Full b := by
  intro u hu
  obtain ⟨v,hv⟩ := zm.separation (T.mem (.app 1 0) 2) (push (j.up f) (env u)) (j.up a)
  have spec (x) : M.mem x v ↔ M.mem x (j.up a) ∧ M.mem (get M (j.up f) x) u := by
    simp [hv,T.eval,push,env]
  obtain ⟨w,e⟩ := full v (fun x hx => ((spec _).mp hx).1)
  obtain ⟨t,ht⟩ := zn.separation (F.ex (F.conj (.mem 0 2) (F.edge 3 0 1)))
    (push w (env f)) b
  have spec' (x) : N.mem x t ↔ N.mem x b ∧ ∃ i, N.mem i w ∧ N.atPair f i x := by
    simp [ht,push,env]
  have k (i) (hi : N.mem i a) : N.mem i w ↔ M.mem (j.up (N.app f i)) u := by
    rw [←j.mem,e,spec,getMap (j.mapUp hf) (j.mem.mpr hi),j.evaluate (graph hf) hi]
    exact and_iff_right (j.mem.mpr hi)
  refine ⟨t,zm.ext _ _ (fun x => ?_)⟩
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := (j.members _ _).mp h
    obtain ⟨_,i,hi,he⟩ := (spec' _).mp hy
    obtain ⟨ha,rfl⟩ := val (graph hf) he
    exact (k _ ha).mp hi
  intro hx
  obtain ⟨y,hy,rfl⟩ := (j.members _ _).mp (hu _ hx)
  obtain ⟨i,hi,rfl⟩ := onto _ hy
  exact j.mem.mpr ((spec' _).mpr ⟨hy,i,(k i hi).mpr hx,(hf.2 i hi).2⟩)

variable {c q : N.obj}

theorem fullOmega (hc : Cantor N c) (hc' : Cantor M (j.up c)) : j.Full N.omega := by
  intro u hu
  let P := fun i y => (M.mem i u ∧ y = M.one) ∨ (¬ M.mem i u ∧ y = M.empty)
  have dp : DefRel M P := by
    refine ⟨F.disj (F.conj (.mem 1 2) (.eq 0 3)) (F.conj (F.neg (.mem 1 2)) (F.blank 0)),
      push u (env M.one),fun i y => ?_⟩
    simp [P,push,env]
  have tot (i) (_ : M.mem i M.omega) : ∃ y, M.mem y M.two ∧ P i y := by
    by_cases h : M.mem i u
    · exact ⟨_,succMem.mpr (.inr rfl),.inl ⟨h,rfl⟩⟩
    exact ⟨_,succMem.mpr (.inl (succMem.mpr (.inr rfl))),.inr ⟨h,rfl⟩⟩
  have uni (i) (_ : M.mem i M.omega) (x y) (_ : M.mem x M.two) (_ : M.mem y M.two)
      (h : P i x) (k : P i y) : x = y := by
    rcases h with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases k with ⟨k,rfl⟩|⟨k,rfl⟩
    · rfl
    · exact (k h).elim
    · exact (h k).elim
    rfl
  obtain ⟨g,hg,k⟩ := makeGraph dp tot uni
  obtain ⟨f,hf,rfl⟩ := (j.members _ _).mp ((hc' _).mpr hg)
  obtain ⟨w,hw⟩ := zn.separation (F.edge 1 0 2) (push f (env N.one)) N.omega
  have spec (i) : N.mem i w ↔ N.mem i N.omega ∧ N.atPair f i N.one := by
    simp [hw,push,env]
  have bit (i) (hi : N.mem i N.omega) : N.atPair f i N.one ↔ M.mem (j.up i) u := by
    have hi' : M.mem (j.up i) M.omega := j.omega ▸ j.mem.mpr hi
    have h := k _ hi'
    have one : j.up N.one = M.one := by rw [Sets.one,j.succ,j.empty];rfl
    constructor
    · intro he
      have eq : M.app (j.up f) (j.up i) = M.one :=
        (val (graph hg) (j.edge.mpr he)).2.symm.trans one
      exact h.elim And.left (fun k' => (nonzero M.empty (eq.symm.trans k'.2)).elim)
    intro h'
    have eq := (h.resolve_right (fun v => v.1 h')).2
    rw [j.evaluate (graph ((hc _).mp hf)) hi,←one] at eq
    rw [←j.injective eq]
    exact (((hc _).mp hf).2 i hi).2
  refine ⟨w,zm.ext _ _ (fun x => ?_)⟩
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hx
    obtain ⟨hi',he⟩ := (spec _).mp hi
    exact (bit _ hi').mp he
  intro hx
  obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp (hu _ hx)
  exact j.mem.mpr ((spec _).mpr ⟨hi,(bit _ hi).mpr hx⟩)

theorem eventual (hx : N.Map x N.omega N.two) (hy : N.Map y N.omega N.two) :
    E0 M (j.up x) (j.up y) ↔ E0 N x y := by
  rw [E0,E0,←j.omega]
  constructor
  · rintro ⟨n,hn,h⟩
    obtain ⟨k,hk,rfl⟩ := (j.members _ _).mp hn
    refine ⟨k,hk,fun i hi hn' => ?_⟩
    have e := h _ (j.mem.mpr hi) (fun k => hn' (j.mem.mp k))
    rw [j.evaluate (graph hx) hi,j.evaluate (graph hy) hi] at e
    exact j.injective e
  rintro ⟨n,hn,h⟩
  refine ⟨_,j.mem.mpr hn,fun u hu h' => ?_⟩
  obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hu
  rw [j.evaluate (graph hx) hi,j.evaluate (graph hy) hi,h i hi (fun k => h' (j.mem.mpr k))]

theorem orbitUp (hc : Cantor N c) (hx : N.mem x c) (h : Orbit N c x a) :
    Orbit M (j.up c) (j.up x) (j.up a) := by
  intro u
  constructor
  · intro hu
    obtain ⟨y,hy,rfl⟩ := (j.members _ _).mp hu
    obtain ⟨hy',he⟩ := (h _).mp hy
    exact ⟨j.mem.mpr hy',(j.eventual ((hc _).mp hx) ((hc _).mp hy')).mpr he⟩
  rintro ⟨hu,he⟩
  obtain ⟨y,hy,rfl⟩ := (j.members _ _).mp hu
  exact j.mem.mpr ((h _).mpr ⟨hy,(j.eventual ((hc _).mp hx) ((hc _).mp hy)).mp he⟩)

theorem quotientUp (hc : Cantor N c) (hq : Quotient N c q) :
    Quotient M (j.up c) (j.up q) := by
  intro u
  constructor
  · intro hu
    obtain ⟨a,ha,rfl⟩ := (j.members _ _).mp hu
    obtain ⟨x,hx,h⟩ := (hq _).mp ha
    exact ⟨_,j.mem.mpr hx,j.orbitUp hc hx h⟩
  rintro ⟨v,hv,h⟩
  obtain ⟨x,hx,rfl⟩ := (j.members _ _).mp hv
  obtain ⟨a,ha⟩ := orbitExists hc hx
  have e := zm.ext u (j.up a) (fun i => (h i).trans ((j.orbitUp hc hx ha) i).symm)
  rw [e,j.mem,hq]
  exact ⟨x,hx,ha⟩

theorem noInjectionDown {Q : M.obj} (hc : Cantor N c) (hq : Quotient N c q)
    (hQ : Quotient M (j.up c) Q) (ne : ¬ M.AtMost Q (j.up s)) : ¬ N.AtMost q s := by
  have e := zm.ext Q (j.up q) (fun i => (hQ i).trans ((j.quotientUp hc hq) i).symm)
  rw [e] at ne
  exact fun h => ne (j.atMostUp h)

theorem assignmentUp (hc : Cantor N c) (hc' : Cantor M (j.up c)) (hs : SubHC N s)
    (h : Simultaneous N s) : Simultaneous M (j.up s) :=
  j.simultaneousUp (j.fullOmega hc hc') hs h

end Inclusion
end IU611
