import IU13BGmReceiver
import RelayMeetingFiniteNative

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

open IU16410 IU16410.ZFCModel

namespace IU13B.ModelBT.Wadge
open IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}} {P Q F S H U V W A x e u v i r a : M.obj}

/-- The actual history code seen by the original replying player, with I's
current bit present and II's three streams truncated to prior rounds. -/
def NativeReplyHistory (M : ZFCModel.{0}) (i r a : M.obj) : Prop :=
  ∃ n b c d p q, n = M.succ i ∧ M.sub a n ∧ M.sub b i ∧
    M.sub c b ∧ M.sub d b ∧ p = M.ordered a b ∧ q = M.ordered c d ∧
    r = M.ordered p q

theorem nativeReplyHistory_def (M : ZFCModel.{0}) (i r a : Nat) :
    M.D (fun t => NativeReplyHistory M (t i) (t r) (t a)) := by
  unfold NativeReplyHistory
  repeat first | apply D.some | apply D.both | apply D.succEq | apply D.sub | apply D.orderedEq

def NativeReplyBit (M : ZFCModel.{0}) (F i r : M.obj) : Prop :=
  ∃ a b, NativeReplyHistory M i r a ∧ M.atPair F a b ∧ M.mem i b

theorem nativeReplyBit_def (M : ZFCModel.{0}) (F i r : Nat) :
    M.D (fun t => NativeReplyBit M (t F) (t i) (t r)) := by
  unfold NativeReplyBit
  apply D.some
  apply D.some
  apply D.both
  · exact nativeReplyHistory_def M (i+2) (r+2) 1
  exact (D.atPair M (F+2) 1 0).both (D.atom M (i+2) 0)

theorem native_reply_set (Q F : M.obj) :
    ∃ S, M.Rel M.omega Q S (NativeReplyBit M F) ∧ token M M.omega S True := by
  obtain ⟨S,h⟩ := M.relate M.omega Q (M.env F)
    (fun s => NativeReplyBit M (s 2) (s 0) (s 1)) (nativeReplyBit_def M 5 0 1)
  refine ⟨S,h,?_⟩
  intro t ht
  obtain ⟨i,r,hi,hr,rfl⟩ := h.1 _ ht
  obtain ⟨a,z,⟨n,b,c,d,p,q,hn,ha,hb,hc,hd,hp,hq,er⟩,_,_⟩ := (h.2 _ _ hi hr).mp ht
  exact ⟨i,n,a,b,c,d,p,q,r,hi,.inl ⟨trivial,hn⟩,ha,hb,hc,hd,hp,hq,er,rfl⟩

theorem native_reply_prefix_real (hi : M.mem i M.omega) (h : NativeReplyHistory M i r a) :
    real M a := by
  obtain ⟨n,_,_,_,_,_,rfl,ha,_,_,_,_,_,_⟩ := h
  exact (M.laws.power_spec _ _).mpr (fun _ j =>
    M.omega_ord.1 _ (M.laws.infinity.1.2 _ hi) _ (ha _ j))

theorem native_reply_sub
    (rr : M.Rel M.omega Q U (NativeReplyBit M F))
    {G : M.obj} (ss : M.Rel M.omega Q H (NativeReplyBit M G))
    (mf : M.Map F (M.power M.omega) (M.power M.omega))
    (mg : M.Map G (M.power M.omega) (M.power M.omega))
    (sub : ∀ a, real M a → M.sub (M.app F a) (M.app G a)) :
    M.sub U H := by
  intro t ht
  obtain ⟨i,r,hi,hr,rfl⟩ := rr.1 _ ht
  obtain ⟨a,b,history,ab,ib⟩ := (rr.2 _ _ hi hr).mp ht
  have ar := native_reply_prefix_real hi history
  rw [←map_at mf ab] at ib
  exact (ss.2 _ _ hi hr).mpr ⟨a,_,history,(mg.2 _ ar).2,sub _ ar _ ib⟩

theorem native_reply_bit_read
    (pp : M.Product (M.power M.omega) (M.power M.omega) P)
    (qq : M.Product P P Q)
    (rr : M.Rel M.omega Q S (NativeReplyBit M F)) (causal : ReplyCausal M F)
    (hi : M.mem i M.omega) (hx : real M x)
    (hu : M.sub u e) (hv : M.sub v e) :
    playBit M S i (M.succ i) x e u v ↔ M.mem i (M.app F x) := by
  have hn := M.laws.infinity.1.2 _ hi
  have small {n a x : M.obj} (hn : M.mem n M.omega) (p : part M n x a) : real M a :=
    (M.laws.power_spec _ _).mpr (fun _ h => M.omega_ord.1 _ hn _ ((p _).mp h).1)
  have input {a : M.obj} (p : part M (M.succ i) x a) :
      (M.mem i (M.app F a) ↔ M.mem i (M.app F x)) := by
    exact causal.2 _ hi _ _ (small hn p) hx (fun _ j => (p _).trans (and_iff_right j))
  constructor
  · rintro ⟨a,b,c,d,p,q,r,pa,pb,pc,pd,rfl,rfl,rfl,hit⟩
    let R := M.ordered (M.ordered a b) (M.ordered c d)
    have aa := (pp _).mpr ⟨a,b,small hn pa,small hi pb,rfl⟩
    have bb := (pp _).mpr ⟨c,d,small hi pc,small hi pd,rfl⟩
    have hR : M.mem R Q := (qq _).mpr ⟨_,_,aa,bb,rfl⟩
    obtain ⟨a',z,⟨_,b',c',d',p',q',_,_,_,_,_,rfl,rfl,eq⟩,ab,iz⟩ :=
      (rr.2 _ _ hi hR).mp hit
    have ea : a = a' := (ordered_inj (M := M) (ordered_inj (M := M) eq).1).1
    subst a'
    exact (input pa).mp ((map_at causal.1 ab) ▸ iz)
  · intro hit
    obtain ⟨a,ar,pa⟩ := truncate hn x
    obtain ⟨b,br,pb⟩ := truncate hi e
    obtain ⟨c,cr,pc⟩ := truncate hi u
    obtain ⟨d,dr,pd⟩ := truncate hi v
    let R := M.ordered (M.ordered a b) (M.ordered c d)
    have hR : M.mem R Q := (qq _).mpr ⟨_,_,(pp _).mpr ⟨a,b,ar,br,rfl⟩,
      (pp _).mpr ⟨c,d,cr,dr,rfl⟩,rfl⟩
    have h : NativeReplyHistory M i R a := ⟨_,b,c,d,_,_,rfl,
      fun _ j => ((pa _).mp j).1,fun _ j => ((pb _).mp j).1,
      fun _ j => (pb _).mpr ⟨((pc _).mp j).1,hu _ ((pc _).mp j).2⟩,
      fun _ j => (pb _).mpr ⟨((pd _).mp j).1,hv _ ((pd _).mp j).2⟩,rfl,rfl,rfl⟩
    exact ⟨a,b,c,d,_,_,R,pa,pb,pc,pd,rfl,rfl,rfl,
      (rr.2 _ _ hi hR).mpr ⟨a,_,h,(causal.1.2 _ ar).2,(input pa).mpr hit⟩⟩

theorem native_valid_reply_tracks (hu : M.sub U H) (hv : M.sub V H)
    (ur : real M u) (vr : real M v) (p : againstII M H U V x e u v) :
    M.sub u e ∧ M.sub v e := by
  constructor
  · intro i hi
    obtain ⟨_,rfl,t,z,_⟩ := p i ((M.laws.power_spec _ _).mp ur _ hi)
    obtain ⟨a,b,c,d,j,k,l,aa,bb,cc,dd,r,s,q,w⟩ := z.mp hi
    exact t.mpr ⟨a,b,c,d,j,k,l,aa,bb,cc,dd,r,s,q,hu _ w⟩
  · intro i hi
    obtain ⟨_,rfl,t,_,z⟩ := p i ((M.laws.power_spec _ _).mp vr _ hi)
    obtain ⟨a,b,c,d,j,k,l,aa,bb,cc,dd,r,s,q,w⟩ := z.mp hi
    exact t.mpr ⟨a,b,c,d,j,k,l,aa,bb,cc,dd,r,s,q,hv _ w⟩

/-- Actual original Wadge strategy table reconstructed from three internally
coded causal reply streams. The original mark-and-pass legality and
payoff stay on the same exact model and pair relation. -/
theorem native_winsII_of_causal_maps {F G J : M.obj}
    (cf : ReplyCausal M F) (cg : ReplyCausal M G) (cj : ReplyCausal M J)
    (gu : ∀ x, real M x → M.sub (M.app G x) (M.app F x))
    (jv : ∀ x, real M x → M.sub (M.app J x) (M.app F x))
    (w : ∀ x, real M x →
      winII M M.omega W A x (M.app F x) (M.app G x) (M.app J x)) :
    ∃ H U V, winsII M W A H U V := by
  obtain ⟨P,pp⟩ := M.cartesian (M.power M.omega) (M.power M.omega)
  obtain ⟨Q,qq⟩ := M.cartesian P P
  obtain ⟨H,rh,ht⟩ := native_reply_set Q F
  obtain ⟨U,ru,_⟩ := native_reply_set Q G
  obtain ⟨V,rv,_⟩ := native_reply_set Q J
  have subU := native_reply_sub ru rh cg.1 cf.1 gu
  have subV := native_reply_sub rv rh cj.1 cf.1 jv
  refine ⟨H,U,V,ht,subU,subV,?_⟩
  intro x e u v hx he hu hv p
  have h := native_valid_reply_tracks subU subV hu hv p
  have eq (i : M.obj) (hi : M.mem i M.omega) :
      (M.mem i e ↔ M.mem i (M.app F x)) ∧
      (M.mem i u ↔ M.mem i (M.app G x)) ∧
      (M.mem i v ↔ M.mem i (M.app J x)) := by
    obtain ⟨_,rfl,ea,ua,va⟩ := p i hi
    exact ⟨ea.trans (native_reply_bit_read pp qq rh cf hi hx h.1 h.2),
      ua.trans (native_reply_bit_read pp qq ru cg hi hx h.1 h.2),
      va.trans (native_reply_bit_read pp qq rv cj hi hx h.1 h.2)⟩
  have ee := real_ext he (cf.1.2 _ hx).1 (fun _ hi => (eq _ hi).1)
  have uu := real_ext hu (cg.1.2 _ hx).1 (fun _ hi => (eq _ hi).2.1)
  have vv := real_ext hv (cj.1.2 _ hx).1 (fun _ hi => (eq _ hi).2.2)
  rw [ee,uu,vv]
  exact w _ hx

end IU13B.ModelBT.Wadge
