import FirstTransitive
/-! Turn meeting the actual internal dense subsets into the existing
Generic structure using the donor's already checked definability lemmas. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.FirstTrace
variable {V M : ZFCModel.{0}}

variable {G : Set V.obj} {D : V.obj}

def MeetsDense (V : ZFCModel.{0}) (G : Set V.obj) :=
  ∀ D, DenseIn V (pres V).carrier D → ∃ p ∈ G, V.mem p D

theorem Generic_meet (g : Generic (first V) G) : MeetsDense V G := by
  intro D d
  exact meet_set g (fun p h => by
    obtain ⟨q,m,l⟩ := d.2 p (((pres V).valid _).mpr h)
    exact ⟨q,⟨((pres V).valid _).mp (d.1 _ m),h,l⟩,m⟩)

theorem decide_ground (h : MeetsDense V G) (D : V.obj) :
    ∃ p ∈ G, DecidesAt (first V) (fun x => V.mem x D) p := by
  obtain ⟨L,t⟩ := V.cut (pres V).carrier (push (pres V).edges (V.env D))
    (fun s => V.mem (s 0) (s 2) ∨ ∀ q, V.atPair (s 1) q (s 0) → ¬ V.mem q (s 2)) (by int16410)
  have eq (p) : V.mem p L ↔ Valid V p ∧ DecidesAt (first V) (fun x => V.mem x D) p := by
    apply (t p).trans
    refine and_congr ((pres V).valid _) (or_congr Iff.rfl (forall_congr' fun q => ?_))
    exact imp_congr ((pres V).edge _ _) Iff.rfl
  have d : DenseIn V (pres V).carrier L := by
    refine ⟨fun _ e => ((t _).mp e).1,?_⟩
    intro p hp
    by_cases w : ∃ q, Refines (first V) q p ∧ V.mem q D
    · obtain ⟨q,l,u⟩ := w
      exact ⟨q,(eq _).mpr ⟨l.1,.inl u⟩,l.2.2⟩
    · exact ⟨p,(eq _).mpr ⟨((pres V).valid _).mp hp,.inr fun q r m => w ⟨q,r,m⟩⟩,fun _ m => m⟩
  obtain ⟨p,gp,m⟩ := h L d
  exact ⟨p,gp,((eq _).mp m).2⟩

theorem decide_code (h : MeetsDense V G) (vg : ∀ p ∈ G, Valid V p)
    {R : V.obj → Prop} (eq : ∀ p, Valid V p → (V.mem p D ↔ R p)) :
    ∃ p ∈ G, DecidesAt (first V) R p := by
  obtain ⟨p,gp,m|no⟩ := decide_ground h D
  · exact ⟨p,gp,.inl ((eq _ (vg p gp)).mp m)⟩
  · exact ⟨p,gp,.inr fun q l k => no q l ((eq _ l.1).mpr k)⟩

theorem generic_of_meets (h : MeetsDense V G) (ne : G.Nonempty)
    (vg : ∀ p ∈ G, Valid V p)
    (up : ∀ p ∈ G, ∀ q, Refines (first V) p q → q ∈ G)
    (dir : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, Refines (first V) r p ∧ Refines (first V) r q) :
    Generic (first V) G := by
  refine ⟨ne,vg,up,dir,decide_ground h,?_,?_⟩
  · intro s φ
    obtain ⟨L,t⟩ := V.cut (pres V).carrier (push (pres V).edges s)
      _ (dInterpret V φ 1 0 (fun i => i+2))
    apply decide_code h vg (D := L)
    intro p hp
    apply (t p).trans
    exact (and_iff_right (((pres V).valid _).mpr hp)).trans (interpret_iff (pres V) φ s hp)
  · intro s φ
    obtain ⟨L,t⟩ := V.cut (pres V).carrier (push (pres V).edges s)
      (fun a => ∃ x, ∀ q, V.atPair (a 1) q (a 0) →
        ¬ Interpret V (a 1) (push x (fun i => a (i+2))) φ q)
      (by
        apply D.some
        apply D.every
        apply D.imp
        · apply D.atPair
        · apply D.neg
          exact dPush V φ 3 0 1 (fun i => i+4))
    apply decide_code h vg (D := L)
    intro p hp
    apply (t p).trans
    apply (and_iff_right (((pres V).valid _).mpr hp)).trans
    refine exists_congr fun x => forall_congr' fun q => ?_
    constructor
    · intro a l w
      exact a (((pres V).edge _ _).mpr l) ((interpret_iff (pres V) _ _ l.1).mpr w)
    · intro a l w
      have u := ((pres V).edge _ _).mp l
      exact a u ((interpret_iff (pres V) _ _ u.1).mp w)

end IU13B2.Dyadic.FirstTrace
