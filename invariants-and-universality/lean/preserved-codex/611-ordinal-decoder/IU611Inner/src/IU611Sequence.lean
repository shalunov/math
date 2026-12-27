import IU611Descent

/-! An actual ω-sequence of Cantor reals is encoded by one subset of
ω × ω. This gives one real parameter for any finite or countable list
of lifts through an internal surjection. -/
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

theorem sequencesSmall (hc : Cantor M c) (h : ∀ x, M.mem x b → M.Map x M.omega c) :
    Small M b := by
  obtain ⟨t,ht⟩ := productExists M.omega M.omega
  have ct : M.AtMost t M.omega := countableSquare (subsetInj (subRefl _)) (fun _ k => (ht _).mp k)
  let Bit := fun x u => ∃ i j v, u = M.ordered i j ∧ M.atPair x i v ∧ M.atPair v j M.one
  let R := fun x w => ∀ u, M.mem u w ↔ M.mem u t ∧ Bit x u
  have dr : DefRel M R := by apply D.binary;unfold R Bit;fo
  have ex (x) (_ : M.mem x b) : ∃ w, M.mem w (M.power t) ∧ R x w := by
    obtain ⟨w,hw⟩ := separate t (P:=Bit x) (by unfold Bit;fo)
    exact ⟨w,(z.power_spec ..).mpr (fun _ k => ((hw _).mp k).1),hw⟩
  obtain ⟨p,hp,k⟩ := makeGraph dr ex (fun _ _ _ _ _ _ l m => z.ext _ _
    (fun u => (l _).trans (m u).symm))
  have bit (x) (hx : M.mem x b) (i j) (hi : M.mem i M.omega) (hj : M.mem j M.omega) :
      M.atPair (M.app p x) i j ↔ M.app (M.app x i) j = M.one := by
    have m := h x hx
    have l := (hc _).mp (m.2 _ hi).1
    rw [Sets.atPair,k _ hx]
    constructor
    · rintro ⟨_,i',j',v,e,q,r⟩
      obtain ⟨rfl,rfl⟩ := orderedEq.mp e
      rw [(val (graph m) q).2] at r
      exact (val (graph l) r).2.symm
    intro e
    unfold Bit;rw [←e]
    exact ⟨(ht _).mpr ⟨_,_,hi,hj,rfl⟩,_,_,_,rfl,(m.2 _ hi).2,(l.2 _ hj).2⟩
  apply atMostTrans _ (powersMono ct)
  refine ⟨_,hp,fun x y hx hy e => graphExt (graph (h x hx)) (graph (h y hy)) (fun i hi => ?_)⟩
  have l := (hc _).mp ((h x hx).2 _ hi).1
  have m := (hc _).mp ((h y hy).2 _ hi).1
  apply graphExt (graph l) (graph m)
  intro j hj
  have same := bit _ hx _ _ hi hj
  rw [e,bit _ hy _ _ hi hj] at same
  have cases₂ (v) (hv : M.mem v M.two) : v = M.empty ∨ v = M.one :=
    (succMem.mp hv).imp_left (fun p => (succMem.mp p).resolve_left (z.empty_spec _))
  by_cases ne : M.app (M.app x i) j = M.one
  · exact ne.trans (same.mpr ne).symm
  exact ((cases₂ _ (l.2 _ hj).1).resolve_right ne).trans
    ((cases₂ _ (m.2 _ hj).1).resolve_right (fun q => ne (same.mp q))).symm

theorem liftSequence (hc : Cantor M c) (ad : AD M) (hf : M.Map f c d) (o : M.Onto f c d)
    (hx : M.Map x M.omega d) :
    ∃ y, M.Map y M.omega c ∧ ∀ i, M.mem i M.omega → M.app f (M.app y i) = M.app x i := by
  obtain ⟨b,hb⟩ := powerMaps M.omega M.omega
  let R := fun i t => M.mem t c ∧ ∃ k, M.atPair f t k ∧ M.atPair x i k
  have dr : DefRel M R := by apply D.binary;unfold R;fo
  have ex (i) (hi : M.mem i M.omega) : ∃ t, M.mem t b ∧ R i t := by
    obtain ⟨t,ht,e⟩ := o _ (hx.2 _ hi).1
    exact ⟨_,(hb _).mpr (cantorBaire hc ht),ht,_,(hf.2 _ ht).2,by rw [e];exact (hx.2 _ hi).2⟩
  obtain ⟨y,hy,k⟩ := countableChoice ad hb dr ex
  have l (i) (hi : M.mem i M.omega) : R i (M.app y i) := by
    have q := k _ hi;rw [getMap hy hi] at q;exact q
  refine ⟨y,⟨hy.1,fun i hi => ⟨(l i hi).1,(hy.2 i hi).2⟩⟩,fun i hi => ?_⟩
  obtain ⟨_,_,u,v⟩ := l _ hi
  exact (val (graph hf) u).2.symm.trans (val (graph hx) v).2

end IU611.L
