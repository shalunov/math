import IU13BNativeCausalWadgeReply

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

open IU16410 IU16410.ZFCModel

namespace IU13B.ModelBT.Wadge
open IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}} {P Q B D F S W A x e u v i : M.obj}

/-- A model-coded leading response to the opponent's three real streams.
Its current bit depends only on completed prior rounds. -/
def LeadTripleCausal (M : ZFCModel.{0}) (D F : M.obj) : Prop :=
  M.Map F D (M.power M.omega) ∧
  ∀ i, M.mem i M.omega → ∀ e u v e' u' v', real M e → real M u → real M v →
    real M e' → real M u' → real M v' →
    same M i e e' → same M i u u' → same M i v v' →
    (M.mem i (M.app F (M.ordered e (M.ordered u v))) ↔
      M.mem i (M.app F (M.ordered e' (M.ordered u' v'))))

/-- Literal previous-round history and evaluation of the coded response
function at the three truncated opposing streams. -/
def NativeLeadBit (M : ZFCModel.{0}) (F i r : M.obj) : Prop :=
  ∃ a b c d p q t z, M.sub a i ∧ M.sub b i ∧ M.sub c b ∧ M.sub d b ∧
    p = M.ordered a b ∧ q = M.ordered c d ∧ r = M.ordered p q ∧
    t = M.ordered b q ∧ M.atPair F t z ∧ M.mem i z

theorem nativeLeadBit_def (M : ZFCModel.{0}) (F i r : Nat) :
    M.D (fun t => NativeLeadBit M (t F) (t i) (t r)) := by
  unfold NativeLeadBit
  repeat first | apply D.some | apply D.both | apply D.sub | apply D.orderedEq |
    apply D.atPair | apply D.atom

theorem native_lead_set (Q F : M.obj) :
    ∃ S, M.Rel M.omega Q S (NativeLeadBit M F) ∧ token M M.omega S False := by
  obtain ⟨S,h⟩ := M.relate M.omega Q (M.env F)
    (fun s => NativeLeadBit M (s 2) (s 0) (s 1)) (nativeLeadBit_def M 5 0 1)
  refine ⟨S,h,?_⟩
  intro t ht
  obtain ⟨i,r,hi,hr,rfl⟩ := h.1 _ ht
  obtain ⟨a,b,c,d,p,q,z,f,ha,hb,hc,hd,hp,hq,ee,_,_,_⟩ := (h.2 _ _ hi hr).mp ht
  exact ⟨i,i,a,b,c,d,p,q,r,hi,.inr ⟨not_false,rfl⟩,
    ha,hb,hc,hd,hp,hq,ee,rfl⟩

theorem native_lead_bit_read
    (pp : M.Product (M.power M.omega) (M.power M.omega) P)
    (qq : M.Product P P Q)
    (bb : M.Product (M.power M.omega) (M.power M.omega) B)
    (dd : M.Product (M.power M.omega) B D)
    (rr : M.Rel M.omega Q S (NativeLeadBit M F)) (causal : LeadTripleCausal M D F)
    (hi : M.mem i M.omega) (he : real M e) (ur : real M u) (vr : real M v)
    (hu : M.sub u e) (hv : M.sub v e) :
    playBit M S i i x e u v ↔ M.mem i (M.app F (M.ordered e (M.ordered u v))) := by
  have small {a x : M.obj} (p : part M i x a) : real M a :=
    (M.laws.power_spec _ _).mpr (fun _ h => M.omega_ord.1 _ hi _ ((p _).mp h).1)
  have input {b c d : M.obj} (pb : part M i e b) (pc : part M i u c) (pd : part M i v d) :
      (M.mem i (M.app F (M.ordered b (M.ordered c d))) ↔
        M.mem i (M.app F (M.ordered e (M.ordered u v)))) := by
    exact causal.2 _ hi _ _ _ _ _ _ (small pb) (small pc) (small pd) he ur vr
      (fun _ j => (pb _).trans (and_iff_right j))
      (fun _ j => (pc _).trans (and_iff_right j))
      (fun _ j => (pd _).trans (and_iff_right j))
  constructor
  · rintro ⟨a,b,c,d,p,q,r,pa,pb,pc,pd,rfl,rfl,rfl,hit⟩
    let R := M.ordered (M.ordered a b) (M.ordered c d)
    have hR : M.mem R Q := (qq _).mpr ⟨_,_, (pp _).mpr ⟨a,b,small pa,small pb,rfl⟩,
      (pp _).mpr ⟨c,d,small pc,small pd,rfl⟩,rfl⟩
    obtain ⟨a',b',c',d',p',q',t,z,_,_,_,_,rfl,rfl,eq,rfl,az,iz⟩ :=
      (rr.2 _ _ hi hR).mp hit
    have h := ordered_inj (M := M) eq
    have eb : b = b' := (ordered_inj (M := M) h.1).2
    obtain ⟨ec,ed⟩ := ordered_inj (M := M) h.2
    subst b'
    subst c'
    subst d'
    exact (input pb pc pd).mp ((map_at causal.1 az) ▸ iz)
  · intro hit
    obtain ⟨a,ar,pa⟩ := truncate hi x
    obtain ⟨b,br,pb⟩ := truncate hi e
    obtain ⟨c,cr,pc⟩ := truncate hi u
    obtain ⟨d,dr,pd⟩ := truncate hi v
    let R := M.ordered (M.ordered a b) (M.ordered c d)
    have hR : M.mem R Q := (qq _).mpr ⟨_,_,(pp _).mpr ⟨a,b,ar,br,rfl⟩,
      (pp _).mpr ⟨c,d,cr,dr,rfl⟩,rfl⟩
    have bt : M.mem (M.ordered b (M.ordered c d)) D :=
      (dd _).mpr ⟨b,_,br,(bb _).mpr ⟨c,d,cr,dr,rfl⟩,rfl⟩
    exact ⟨a,b,c,d,_,_,R,pa,pb,pc,pd,rfl,rfl,rfl,(rr.2 _ _ hi hR).mpr
      ⟨a,b,c,d,_,_,_,_,fun _ j => ((pa _).mp j).1,fun _ j => ((pb _).mp j).1,
        fun _ j => (pb _).mpr ⟨((pc _).mp j).1,hu _ ((pc _).mp j).2⟩,
        fun _ j => (pb _).mpr ⟨((pd _).mp j).1,hv _ ((pd _).mp j).2⟩,
        rfl,rfl,rfl,rfl,(causal.1.2 _ bt).2,(input pb pc pd).mpr hit⟩⟩

/-- Convert a genuine internal causal leading map into the original Wadge
winning token strategy on the same payoff. No game-determinacy premise
or change to the legal histories is used here. -/
theorem native_winsI_of_causal_triple
    (bb : M.Product (M.power M.omega) (M.power M.omega) B)
    (dd : M.Product (M.power M.omega) B D)
    (cf : LeadTripleCausal M D F)
    (w : ∀ e u v, real M e → real M u → real M v → M.sub u e → M.sub v e →
      ¬winII M M.omega W A (M.app F (M.ordered e (M.ordered u v))) e u v) :
    ∃ S, winsI M W A S := by
  obtain ⟨P,pp⟩ := M.cartesian (M.power M.omega) (M.power M.omega)
  obtain ⟨Q,qq⟩ := M.cartesian P P
  obtain ⟨S,rs,st⟩ := native_lead_set (M := M) Q F
  refine ⟨S,st,?_⟩
  intro x e u v hx he hu hv pu pv history
  have m : M.mem (M.ordered e (M.ordered u v)) D :=
    (dd _).mpr ⟨e,_,he,(bb _).mpr ⟨u,v,hu,hv,rfl⟩,rfl⟩
  have eq := real_ext hx (cf.1.2 _ m).1 (fun i hi =>
    (history i hi).trans (native_lead_bit_read pp qq bb dd rs cf hi he hu hv pu pv))
  rw [eq]
  exact w _ _ _ he hu hv pu pv

end IU13B.ModelBT.Wadge
