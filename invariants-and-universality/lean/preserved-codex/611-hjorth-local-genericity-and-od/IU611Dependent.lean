import IU611LocalSize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open IU16410
noncomputable section
namespace IU611.Hjorth
universe u
open IU611.L IU611.Martin
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


theorem dcSmall (dc : DCR M) (hc : Cantor M c) (small : Small M a)
    {R : M.obj → M.obj → Prop} (d : DefRel M R) (hx : M.mem x a)
    (step : ∀ y, M.mem y a → ∃ w, M.mem w a ∧ R y w) :
    ∃ f, M.Map f M.omega a ∧ M.app f M.empty = x ∧
      ∀ i, M.mem i M.omega → R (M.app f i) (M.app f (M.succ i)) := by
  obtain ⟨p,m,o⟩ := (small.real hc).total (fun e => z.empty_spec _ (e ▸ hx))
  let S := fun u v => ∃ y w, M.atPair p u y ∧ M.atPair p v w ∧ R y w
  have ds : DefRel M S := by
    apply D.binary;unfold S;repeat' first | apply two d | foStep
  obtain ⟨r,k,e⟩ := binarySet c ds
  have eq (u v) (hu : M.mem u c) (hv : M.mem v c) :
      M.atPair r u v ↔ R (M.app p u) (M.app p v) := by
    rw [e u v hu hv]
    constructor
    · rintro ⟨_,_,l,b,h⟩
      rwa [(val (graph m) l).2,(val (graph m) b).2] at h
    exact fun h => ⟨_,_,(m.2 _ hu).2,(m.2 _ hv).2,h⟩
  have serial (u) (hu : M.mem u c) : ∃ v, M.mem v c ∧ M.atPair r u v := by
    obtain ⟨_,hw,l⟩ := step _ (m.2 _ hu).1
    obtain ⟨_,hv,rfl⟩ := o _ hw
    exact ⟨_,hv,(eq _ _ hu hv).mpr l⟩
  obtain ⟨u,hu,he⟩ := o _ hx
  obtain ⟨t,mt,init,b⟩ := dc c r (fun _ => cantorBaire hc) k serial u hu
  obtain ⟨s,ms,v⟩ := compose mt m
  refine ⟨_,ms,by rw [v _ z.infinity.1.1,init,he],fun i hi => ?_⟩
  have h := z.infinity.1.2 _ hi
  rw [v _ hi,v _ h]
  exact (eq _ _ (mt.2 _ hi).1 (mt.2 _ h).1).mp (b _ hi)

def Timed (M : Sets.{u}) (R : M.obj → M.obj → M.obj → Prop) (s t : M.obj) :=
  ∃ i j p q, s = M.ordered i p ∧ t = M.ordered j q ∧ j = M.succ i ∧ R i p q

theorem timedStep {R : M.obj → M.obj → M.obj → Prop} (h : Timed M R s t)
    (e : s = M.ordered i p) :
    ∃ q, t = M.ordered (M.succ i) q ∧ R i p q := by
  obtain ⟨_,_,_,_,k,l,rfl,h⟩ := h
  obtain ⟨rfl,rfl⟩ := orderedEq.mp (k.symm.trans e)
  exact ⟨_,l,h⟩

theorem dcTimed (dc : DCR M) (hc : Cantor M c) (small : Small M a)
    {R : M.obj → M.obj → M.obj → Prop} (d : DefRel M (Timed M R)) (hx : M.mem x a)
    (step : ∀ i p, M.mem i M.omega → M.mem p a → ∃ q, M.mem q a ∧ R i p q) :
    ∃ f, M.Map f M.omega a ∧ M.app f M.empty = x ∧
      ∀ i, M.mem i M.omega → R i (M.app f i) (M.app f (M.succ i)) := by
  obtain ⟨b,k⟩ := productExists M.omega a
  have start := (k (M.ordered M.empty x)).mpr ⟨_,_,z.infinity.1.1,hx,rfl⟩
  have serial (u) (hu : M.mem u b) : ∃ v, M.mem v b ∧ Timed M R u v := by
    obtain ⟨_,_,hi,hp,rfl⟩ := (k _).mp hu
    obtain ⟨q,hq,l⟩ := step _ _ hi hp
    exact ⟨_,(k _).mpr ⟨_,_,z.infinity.1.2 _ hi,hq,rfl⟩,_,_,_,_,rfl,rfl,rfl,l⟩
  obtain ⟨s,m,l,h⟩ := dcSmall dc hc (smallProduct (omegaSmall M) small k) d start serial
  let P := fun i p => ∃ t, M.atPair s i t ∧ t = M.ordered i p
  have spec (i p) (hi : M.mem i M.omega) : P i p ↔ M.app s i = M.ordered i p := by
    constructor
    · rintro ⟨_,w,e⟩
      exact (val (graph m) w).2.symm.trans e
    exact fun e => ⟨_,(m.2 _ hi).2,e⟩
  have dP : DefRel M P := by apply D.binary;unfold P;repeat' foStep
  have total : ∀ i, M.mem i M.omega → ∃ p, M.mem p a ∧ P i p := by
    apply induct (P:=fun i => ∃ p, M.mem p a ∧ P i p)
    · apply D.unary;unfold P;repeat' foStep
    · exact ⟨_,hx,(spec _ _ z.infinity.1.1).mpr l⟩
    rintro i hi ⟨p,_,e⟩
    have hn := z.infinity.1.2 _ hi
    obtain ⟨q,t,_⟩ := timedStep (h i hi) ((spec _ _ hi).mp e)
    obtain ⟨_,_,_,hw,w⟩ := (k _).mp (m.2 _ hn).1
    obtain ⟨_,rfl⟩ := orderedEq.mp (w.symm.trans t)
    exact ⟨_,hw,(spec _ _ hn).mpr t⟩
  obtain ⟨f,mf,g⟩ := makeGraph dP total (fun i hi p q _ _ u v =>
    (orderedEq.mp (((spec i p hi).mp u).symm.trans ((spec i q hi).mp v))).2)
  have eq (i) (hi : M.mem i M.omega) := (spec i _ hi).mp (g _ hi)
  refine ⟨_,mf,(orderedEq.mp ((eq _ z.infinity.1.1).symm.trans l)).2,?_⟩
  intro i hi
  obtain ⟨q,t,r⟩ := timedStep (h _ hi) (eq _ hi)
  obtain ⟨_,e⟩ := orderedEq.mp (t.symm.trans (eq _ (z.infinity.1.2 _ hi)))
  exact e ▸ r

end IU611.Hjorth
