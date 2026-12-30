import SharpActualEMReceiverGround
import SharpRelativeParameterized

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {d F X : V.obj}

private def emBlockGrowing (V : ZFCModel.{0}) (F i : V.obj) : Prop :=
  ∀ x, V.atPair F i x → V.Ordinal x ∧
    ∀ j y, V.mem j i → V.atPair F j y → V.mem y x

/-- The relative history of a step which strictly increases ordinals
is strictly increasing throughout the ambient ordinal domain. Foundation
is applied in the model to the set of bad indices. -/
theorem sharp_actual_em_unbounded_history {Step : V.obj → V.obj → Prop}
    (step : ∀ x y, V.Ordinal x → Step x y → V.Ordinal y ∧ V.mem x y)
    (od : V.Ordinal d) (fm : V.Map F (V.succ d) X)
    (rule : ∀ i x, V.atPair F i x → relativeHistoryRule V Step i F x) :
    ∀ i, V.mem i (V.succ d) → V.Ordinal (V.app F i) ∧
      ∀ j, V.mem j i → V.mem (V.app F j) (V.app F i) := by
  have os := sharp_em_succ_ordinal od
  obtain ⟨N,read⟩ := V.cut (V.succ d) (V.env F)
    (fun s => ¬ emBlockGrowing V (s 1) (s 0))
    (by unfold emBlockGrowing Sets.Ordinal Sets.isTrans Sets.sub; int16410)
  change ∀ i, V.mem i N ↔ V.mem i (V.succ d) ∧ ¬ emBlockGrowing V F i at read
  have grow (i : V.obj) (hi : V.mem i (V.succ d)) : emBlockGrowing V F i := by
    apply Classical.byContradiction
    intro no
    obtain ⟨n,nn,least⟩ := V.laws.foundation N (nonempty_set ((read _).mpr ⟨hi,no⟩))
    obtain ⟨nd,bad⟩ := (read _).mp nn
    have on := ord_mem os nd
    have prior (b : V.obj) (bn : V.mem b n) : emBlockGrowing V F b :=
      Classical.byContradiction fun fail => least _ bn ((read _).mpr ⟨os.1 _ nd _ bn,fail⟩)
    have entry (b : V.obj) (bn : V.mem b n) := (fm.2 b (os.1 _ nd _ bn)).2
    apply bad
    intro x nx
    by_cases successor : ∃ b, V.mem b n ∧ n = V.succ b
    · obtain ⟨b,bn,e⟩ := successor
      have eb := entry b bn
      obtain ⟨ob,g⟩ := prior b bn _ eb
      obtain ⟨ox,l⟩ := step _ _ ob ((rule _ _ nx).1 b _ bn e eb)
      refine ⟨ox,fun j y jn jy => ?_⟩
      rw [e] at jn
      rcases (V.mem_succ _ _).mp jn with jb|rfl
      · exact ox.1 _ l _ (g _ _ jb jy)
      · exact map_at fm jy ▸ l
    · have union := (rule _ _ nx).2 successor
      have ord (y : V.obj) (yx : V.mem y x) : V.Ordinal y := by
        obtain ⟨b,z,bn,bz,yz⟩ := (union y).mp yx
        exact ord_mem (prior b bn z bz).1 yz
      refine ⟨⟨?_,fun y yx => (ord _ yx).1,
        fun y z yx zx => sharp_actual_em_receiver_compare (ord _ yx) (ord _ zx)⟩,?_⟩
      · intro y yx u uy
        obtain ⟨b,z,bn,bz,yz⟩ := (union _).mp yx
        exact (union _).mpr ⟨b,z,bn,bz,(prior _ bn _ bz).1.1 _ yz _ uy⟩
      · intro j y jn jy
        rcases sharp_em_succ_le (ord_mem on jn) on jn with e|sn
        · exact (successor ⟨j,jn,e.symm⟩).elim
        have es := entry _ sn
        exact (union _).mpr ⟨_,_,sn,es,(prior _ sn _ es).2 _ _
          ((V.mem_succ j j).mpr (.inr rfl)) jy⟩
  intro i hi
  obtain ⟨o,g⟩ := grow i hi _ (fm.2 _ hi).2
  exact ⟨o,fun j ji => g _ _ ji (fm.2 _ (os.1 _ hi _ ji)).2⟩

/-- Read the successor rows as a map of the requested length, including
when the length is zero. No membership in J is required at union stages. -/
theorem sharp_actual_em_unbounded_read {Step : V.obj → V.obj → Prop} {J : V.obj → Prop}
    (step : ∀ x y, V.Ordinal x → Step x y → V.Ordinal y ∧ V.mem x y ∧ J y)
    (od : V.Ordinal d) (history : relativeHistory V Step d F) :
    ∃ G Y, V.Map G d Y ∧ (∀ i, V.mem i d → J (V.app G i)) ∧
      ∀ i j, V.mem i d → V.mem j d → V.mem i j → V.mem (V.app G i) (V.app G j) := by
  obtain ⟨_,Y,rfl,fm,rule⟩ := history
  have grow := sharp_actual_em_unbounded_history
    (fun x y ox xy => ⟨(step x y ox xy).1,(step x y ox xy).2.1⟩) od fm rule
  have sub (i : V.obj) (id' : V.mem i d) : V.mem i (V.succ d) :=
    (V.mem_succ _ _).mpr (.inl id')
  have dom (i : V.obj) (id' : V.mem i d) : V.mem (V.succ i) (V.succ d) :=
    (V.mem_succ _ _).mpr (sharp_em_succ_le (ord_mem od id') od id').symm
  obtain ⟨G,r⟩ := V.relate d Y (V.env F)
    (fun s => ∃ z, z = V.succ (s 0) ∧ V.atPair (s 2) z (s 1))
    (by apply D.some; exact (D.succEq V 0 1).both (D.atPair V 6 0 2))
  change V.Rel d Y G (fun i y => ∃ z, z = V.succ i ∧ V.atPair F z y) at r
  obtain ⟨gm,rr⟩ := r.map (fun i id' => by
    obtain ⟨m,e⟩ := fm.2 _ (dom i id')
    refine ⟨_,m,⟨_,rfl,e⟩,?_⟩
    rintro y _ ⟨_,rfl,h⟩
    exact (map_at fm h).symm)
  have eq (i : V.obj) (id' : V.mem i d) : V.app G i = V.app F (V.succ i) := by
    obtain ⟨_,rfl,h⟩ := rr i id'
    exact (map_at fm h).symm
  refine ⟨G,Y,gm,?_,?_⟩
  · intro i id'
    rw [eq _ id']
    have h := (rule _ _ (fm.2 _ (dom i id')).2).1 i _ ((V.mem_succ _ _).mpr (.inr rfl))
      rfl (fm.2 _ (sub _ id')).2
    exact (step _ _ (grow _ (sub _ id')).1 h).2.2
  · intro i j id' jd ij
    rw [eq _ id',eq _ jd]
    exact (grow _ (dom j jd)).2 _ ((V.mem_succ _ _).mpr
      (sharp_em_succ_le (ord_mem od id') (ord_mem od jd) ij).symm)

end IU13B2.Dyadic.InternalTree.Loom
