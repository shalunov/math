import IU311InternalListContinuity
import IU311InternalWideSlices

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300

variable {d layout f u v : M.obj}

theorem Swap.move_arrays (s : Swap M d u layout f) {x : M.obj} (hx : ArrayOn M d x) :
    ArrayOn M d (move M d f x) := by
  have e := move_spec d f x
  exact ⟨e.1,fun i hi => e.2 i hi ▸ hx.2 _ (s.into _ hi)⟩

theorem unmark_swap (s : Swap M d u layout f) : Swap M d M.empty layout f :=
  ⟨s.graph,s.into,s.inv,s.same,fun _ _ h => (M.empty_spec _ h).elim⟩

/-- Relabel two different fibres with the same actual swap. The
forward/backwards hypotheses are literal mark preservation, not
category hypotheses; proof transports the actual dense open bank. -/
theorem Swap.residual_between (s : Swap M d M.empty layout f)
    (forward : ∀ x, Fits M d u x → Fits M d v (move M d f x))
    (backward : ∀ x, Fits M d v x → Fits M d u (move M d f x))
    {P : M.obj → Prop} (h : Residual M d v P) :
    Residual M d u (fun x => P (move M d f x)) := by
  obtain ⟨G,gt,go⟩ := h
  obtain ⟨H,ht,he⟩ := map_exists M.omega (f:=fun i => pullPatch M d f (read M G i))
    (by unfold pullPatch; repeat' first | with_reducible apply vMove | sBoard)
  refine ⟨H,⟨ht,fun i => ?_⟩,fun x hx pass => ?_⟩
  · rw [he _ i.ok]
    refine ⟨?_,?_⟩
    · intro x hx mem
      obtain ⟨a,ha,ad,n,inside⟩ := (gt.2 i).1 _ (forward x hx) ((pull_iff hx _ _).mp mem)
      obtain ⟨b,hb,bd,_,sb⟩ := s.closed ha ad
      refine ⟨b,hb,bd,n,fun z hz cy => (pull_iff hz _ _).mpr ?_⟩
      exact inside _ (forward z hz) (Swap.cyl d f ad sb cy)
    · intro x hx a ha ad n
      obtain ⟨b,hb,bd,_,sb⟩ := s.closed ha ad
      obtain ⟨y,hy,cy,mem⟩ := (gt.2 i).2 _ (forward x hx) b hb bd n
      have e := Swap.cyl d f ad sb cy
      rw [s.twice ⟨hx.1,empty_sub _⟩] at e
      refine ⟨move M d f y,backward y hy,e,(pull_iff (backward y hy) _ _).mpr ?_⟩
      rwa [s.twice ⟨hy.1,empty_sub _⟩]
  · apply go _ (forward x hx)
    intro i
    have e := pass i
    rw [he _ i.ok] at e
    exact (pull_iff hx _ _).mp e

variable {a b p q : M.obj}

structure MarkSwap (M : Model.{u}) (d layout f a b p q : M.obj) : Prop where
  hand : Swap M d M.empty layout f
  sourceSlots : M.sub a d
  into : M.sub b d
  orig : ArrayOn M a p
  dest : ArrayOn M b q
  domains : ∀ i, M.mem i d → (M.mem i b ↔ M.mem (read M f i) a)
  readback : ∀ i, M.mem i b → read M q i = read M p (read M f i)

theorem MarkSwap.reverse (h : MarkSwap M d layout f a b p q) : MarkSwap M d layout f b a q p := by
  refine ⟨h.hand,h.into,h.sourceSlots,h.dest,h.orig,?_,?_⟩
  · intro i hi
    have e := h.domains _ (h.hand.into _ hi)
    rw [h.hand.inv _ hi] at e
    exact e.symm
  · intro i hi
    have d' := h.sourceSlots _ hi
    have ib := (h.domains _ (h.hand.into _ d')).mpr (by rwa [h.hand.inv _ d'])
    have e := h.readback _ ib
    rw [h.hand.inv _ d'] at e
    exact e.symm

theorem MarkSwap.fit (h : MarkSwap M d layout f a b p q) {x : M.obj} (hx : Fits M d p x) :
    Fits M d q (move M d f x) := by
  refine ⟨h.hand.move_arrays hx.1,fun z hz => ?_⟩
  obtain ⟨i,hi,rfl⟩ := (h.dest.1 _).mp hz
  have hid := h.into _ hi
  have hp := (h.domains _ hid).mp hi
  have re := read_on hx.1.1 (hx.2 _ ((h.orig.1 _).mpr ⟨_,hp,rfl⟩))
  exact ((move_spec _ _ _).1 _).mpr ⟨_,hid,by rw [(move_spec _ _ _).2 _ hid,re,h.readback _ hi]⟩

theorem MarkSwap.transfers {L n H w : M.obj} (h : MarkSwap M d layout f a b p q)
    (observes : ∀ x, ArrayOn M d x → read M L x = observed M n H d layout x) :
    Available M d p L w ↔ Available M d q L w := by
  have inv (x) (hx : ArrayOn M d x) : read M L (move M d f x) = read M L x := by
    rw [observes _ (h.hand.move_arrays hx),observes _ hx,h.hand.invariant ⟨hx,empty_sub _⟩]
  refine ⟨fun h' => ?_,fun h' => ?_⟩
  · exact (h.hand.residual_between (fun _ hx => h.reverse.fit hx) (fun _ hx => h.fit hx) h').mono
      fun x hx e => by rwa [inv x hx.1] at e
  · exact (h.hand.residual_between (fun _ hx => h.fit hx) (fun _ hx => h.reverse.fit hx) h').mono
      fun x hx e => by rwa [inv x hx.1] at e

end IU311Internal

#print axioms IU311Internal.Swap.residual_between
#print axioms IU311Internal.MarkSwap.transfers
