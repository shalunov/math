import OmegaPair16410
import IU13BGmResponse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

open IU16410 IU16410.ZFCModel

namespace IU13B.ModelBT.Wadge
variable {M : ZFCModel.{0}}

/-- The model's own ordered partition of its internal natural round
indices into consecutive three-slot blocks. -/
def MicroRounds (M : ZFCModel.{0}) (d : M.obj) : Prop :=
  M.Map d M.omega M.omega ∧ M.app d M.empty = M.empty ∧
    (∀ n, M.mem n M.omega →
      M.app d (M.succ n) = M.succ (M.succ (M.succ (M.app d n)))) ∧
    (∀ i j, M.mem i M.omega → M.mem j M.omega → M.mem i j →
      M.mem (M.succ (M.succ (M.app d i))) (M.app d j)) ∧
    ∀ k, M.mem k M.omega → ∃ n, M.mem n M.omega ∧
      (k = M.app d n ∨ k = M.succ (M.app d n) ∨ k = M.succ (M.succ (M.app d n)))

private theorem nat_mem_trans {a b c : M.obj} (hc : M.mem c M.omega)
    (ab : M.mem a b) (bc : M.mem b c) : M.mem a c :=
  M.omega_ord.2.1 _ hc _ bc _ ab

private theorem nat_mem_asymm {a b : M.obj} (ha : M.mem a M.omega)
    (ab : M.mem a b) (ba : M.mem b a) : False :=
  not_self M _ (nat_mem_trans ha ab ba)

theorem micro_rounds (M : ZFCModel.{0}) : ∃ d, MicroRounds M d := by
  have zero := M.laws.infinity.1.1
  have succ := M.laws.infinity.1.2
  obtain ⟨R,hR⟩ := M.relate M.omega M.omega (M.env M.empty)
    (fun s => ∃ a b, a = M.succ (s 0) ∧ b = M.succ a ∧ s 1 = M.succ b) (by sets16410)
  obtain ⟨step,ms,ss⟩ := select hR (fun n hn =>
    ⟨_,succ _ (succ _ (succ _ hn)),_,_,rfl,rfl,rfl⟩)
  have step_eq (n) (hn : M.mem n M.omega) :
      M.app step n = M.succ (M.succ (M.succ n)) := by
    obtain ⟨_,_,rfl,rfl,eq⟩ := ss n hn
    exact eq
  obtain ⟨d,md,rd⟩ := M.iterate ms zero
  have base := map_at md rd.1
  have shift (n) (hn : M.mem n M.omega) :
      M.app d (M.succ n) = M.succ (M.succ (M.succ (M.app d n))) :=
    (M.run_eval ms md rd n hn).trans (step_eq _ (md.2 _ hn).1)
  have advance (n) (hn : M.mem n M.omega) : M.mem (M.app d n) (M.app d (M.succ n)) := by
    rw [shift n hn]
    exact (M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl)))))
  let Bound (j : M.obj) :=
    ∀ i a b x y, M.atPair d i a → M.atPair d j b → x = M.succ a →
      y = M.succ x → M.mem i j → M.mem y b
  have bounded : ∀ j, M.mem j M.omega → Bound j := by
    refine M.induct (M.env d)
      (fun s => ∀ i a b x y, M.atPair (s 1) i a → M.atPair (s 1) (s 0) b →
        x = M.succ a → y = M.succ x → M.mem i (s 0) → M.mem y b) (by sets16410) ?_ ?_
    · change Bound M.empty
      exact fun _ _ _ _ _ _ _ _ _ h => (M.laws.empty_spec _ h).elim
    · intro j hj ih
      change Bound j at ih
      change Bound (M.succ j)
      rintro i a b x y h₁ h₂ rfl rfl ij
      rw [← map_at md h₂]
      rcases (M.mem_succ _ _).mp ij with earlier|rfl
      · exact nat_mem_trans ((md.2 _ (succ _ hj)).1)
          (ih i a (M.app d j) _ _ h₁ (md.2 _ hj).2 rfl rfl earlier) (advance _ hj)
      · rw [← map_at md h₁,shift i hj]
        exact (M.mem_succ _ _).mpr (.inr rfl)
  let Cover (k : M.obj) :=
    ∃ n a b c, M.mem n M.omega ∧ M.atPair d n a ∧ b = M.succ a ∧ c = M.succ b ∧
      (k = a ∨ k = b ∨ k = c)
  have cover : ∀ k, M.mem k M.omega → Cover k := by
    refine M.induct (push d (M.env M.omega))
      (fun s => ∃ n a b c, M.mem n (s 2) ∧ M.atPair (s 1) n a ∧
        b = M.succ a ∧ c = M.succ b ∧ (s 0 = a ∨ s 0 = b ∨ s 0 = c))
      (by sets16410) ?_ ?_
    · exact ⟨M.empty,_,_,_,zero,(md.2 _ zero).2,rfl,rfl,.inl base.symm⟩
    · intro k hk h
      change Cover k at h
      change Cover (M.succ k)
      obtain ⟨n,a,b,c,hn,ha,rfl,rfl,idx⟩ := h
      rcases idx with rfl|rfl|rfl
      · exact ⟨n,_,_,_,hn,ha,rfl,rfl,.inr (.inl rfl)⟩
      · exact ⟨n,_,_,_,hn,ha,rfl,rfl,.inr (.inr rfl)⟩
      · have e := (shift n hn).trans (congrArg M.succ (congrArg M.succ (congrArg M.succ (map_at md ha))))
        exact ⟨M.succ n,_,_,_,succ _ hn,(md.2 _ (succ _ hn)).2,rfl,rfl,.inl e.symm⟩
  refine ⟨d,md,base,shift,?_,?_⟩
  · intro i j hi hj ij
    exact bounded j hj i _ _ _ _ (md.2 _ hi).2 (md.2 _ hj).2 rfl rfl ij
  · intro k hk
    obtain ⟨n,a,b,c,hn,ha,rfl,rfl,h⟩ := cover k hk
    exact ⟨n,hn,(map_at md ha).symm ▸ h⟩

def MicroSlot (M : ZFCModel.{0}) (d i k : M.obj) : Prop :=
  k = M.app d i ∨ k = M.succ (M.app d i) ∨ k = M.succ (M.succ (M.app d i))

theorem MicroRounds.slot_mem {d i k : M.obj} (h : MicroRounds M d) (hi : M.mem i M.omega)
    (s : MicroSlot M d i k) : M.mem k M.omega := by
  rcases s with rfl|rfl|rfl
  · exact (h.1.2 _ hi).1
  · exact M.laws.infinity.1.2 _ (h.1.2 _ hi).1
  · exact M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ (h.1.2 _ hi).1)

theorem MicroRounds.earlier_slot {d i j k : M.obj} (h : MicroRounds M d)
    (hi : M.mem i M.omega) (hj : M.mem j M.omega)
    (ij : M.mem i j) (s : MicroSlot M d i k) : M.mem k (M.app d j) := by
  have t := h.2.2.2.1 _ _ hi hj ij
  have hj' := (h.1.2 _ hj).1
  rcases s with rfl|rfl|rfl
  · exact nat_mem_trans hj' ((M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl)))) t
  · exact nat_mem_trans hj' ((M.mem_succ _ _).mpr (.inr rfl)) t
  · exact t

theorem MicroRounds.root_below_of_slot {d i k : M.obj} (_h : MicroRounds M d)
    (_hi : M.mem i M.omega) (s : MicroSlot M d i k) :
    M.app d i = k ∨ M.mem (M.app d i) k := by
  rcases s with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr ((M.mem_succ _ _).mpr (.inr rfl))
  · exact .inr ((M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl))))

theorem MicroRounds.slot_before_root_iff {d i j k : M.obj} (h : MicroRounds M d)
    (hi : M.mem i M.omega) (hj : M.mem j M.omega) (s : MicroSlot M d i k) :
    M.mem k (M.app d j) ↔ M.mem i j := by
  refine ⟨?_,fun b => h.earlier_slot hi hj b s⟩
  intro b
  have wk := h.slot_mem hi s
  rcases M.omega_ord.2.2 _ _ hi hj with rfl|ij|ji
  · rcases h.root_below_of_slot hi s with e|r
    · exact (not_self M _ (e.symm ▸ b)).elim
    · exact (nat_mem_asymm wk b r).elim
  · exact ij
  · have a := h.earlier_slot hj hi ji (Or.inl rfl)
    rcases h.root_below_of_slot hi s with e|r
    · exact (nat_mem_asymm wk b (e ▸ a)).elim
    · exact (nat_mem_asymm wk b (nat_mem_trans wk a r)).elim

theorem MicroRounds.root_before_slot_succ_iff {d i j k : M.obj} (h : MicroRounds M d)
    (hi : M.mem i M.omega) (hj : M.mem j M.omega) (s : MicroSlot M d j k) :
    M.mem (M.app d i) (M.succ k) ↔ M.mem i (M.succ j) := by
  have wk := h.slot_mem hj s
  have wi := (h.1.2 _ hi).1
  have jroot := (h.1.2 _ hj).1
  constructor
  · intro hk
    rcases M.omega_ord.2.2 _ _ hi hj with rfl|ij|ji
    · exact (M.mem_succ _ _).mpr (.inr rfl)
    · exact (M.mem_succ _ _).mpr (.inl ij)
    · have fb := h.earlier_slot hj hi ji s
      rcases (M.mem_succ _ _).mp hk with hlt|eq
      · exact (nat_mem_asymm wi hlt fb).elim
      · exact (not_self M _ (eq.symm ▸ fb)).elim
  · intro ij
    rcases (M.mem_succ _ _).mp ij with old|rfl
    · have a := h.earlier_slot hi hj old (Or.inl rfl)
      rcases h.root_below_of_slot hj s with e|r
      · exact (M.mem_succ _ _).mpr (.inl (e ▸ a))
      · exact (M.mem_succ _ _).mpr (.inl (nat_mem_trans wk a r))
    · exact (M.mem_succ _ _).mpr ((h.root_below_of_slot hi s).elim Or.inr Or.inl)

theorem MicroRounds.slot_same_round {d i j k : M.obj} (h : MicroRounds M d)
    (hi : M.mem i M.omega) (hj : M.mem j M.omega)
    (a : MicroSlot M d i k) (b : MicroSlot M d j k) : i = j := by
  rcases M.omega_ord.2.2 _ _ hi hj with rfl|ij|ji
  · rfl
  · have l := h.earlier_slot hi hj ij a
    exact ((h.slot_before_root_iff hj hj b).mp l |> not_self M j).elim
  · have l := h.earlier_slot hj hi ji b
    exact ((h.slot_before_root_iff hi hi a).mp l |> not_self M i).elim

end IU13B.ModelBT.Wadge
