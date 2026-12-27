import IU11121OuterMap
/-! Diagonal unions of increasing field covers. Prefix formation
is internal induction over the entire model ordinal omega. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}

def Prefix (V : ZFCModel.{0}) (w n k a : V.obj) :=
  ∀ r, V.mem r a ↔ ∃ i p t, V.mem i k ∧ V.atPair w i p ∧ V.atPair p n t ∧ V.mem r t

def ArrayOf (V : ZFCModel.{0}) (w c : V.obj) :=
  (∃ d, V.Map w V.omega d) ∧ ∀ i, V.mem i V.omega → V.Map (V.app w i) V.omega c

theorem prefix_iff (arr : ArrayOf V w c) (kn : V.mem k V.omega) (hn : V.mem n V.omega) :
    Prefix V w n k a ↔
      ∀ r, V.mem r a ↔ ∃ i, V.mem i k ∧ V.mem r (V.app (V.app w i) n) := by
  obtain ⟨⟨_,mw⟩,all⟩ := arr
  refine forall_congr' fun r => iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨i,p,t,ik,wi,pn,rt⟩
    have hi := V.omega_ord.1 _ kn _ ik
    rw [← map_at mw wi] at pn
    exact ⟨i,ik,by rwa [map_at (all i hi) pn]⟩
  · rintro ⟨i,ik,rt⟩
    have hi := V.omega_ord.1 _ kn _ ik
    exact ⟨i,_,_,ik,(mw.2 i hi).2,((all i hi).2 n hn).2,rt⟩

theorem prefix_exists (cl : FieldOf V j x c) (arr : ArrayOf V w c) (hn : V.mem n V.omega) :
    ∀ k, V.mem k V.omega → ∃ a, V.mem a c ∧ Prefix V w n k a := by
  have H := V.induct (push c (push w (V.env n))) (fun z =>
    ∃ a, V.mem a (z 1) ∧ Prefix V (z 2) (z 3) (z 0) a) (by unfold Prefix; int16410)
  apply H
  · exact ⟨V.empty,(cl _).mpr (local_empty V j x),fun _ =>
      iff_of_false (V.laws.empty_spec _) fun ⟨_,_,_,h,_⟩ => V.laws.empty_spec _ h⟩
  intro k hk ih
  obtain ⟨a,ha,read⟩ := ih
  obtain ⟨t,un⟩ := union_set V a (V.app (V.app w k) n)
  refine ⟨t,(cl _).mpr (local_cup ((cl _).mp ha) ((cl _).mp ((arr.2 k hk).2 n hn).1) un),
    (prefix_iff arr (V.laws.infinity.1.2 _ hk) hn).mpr ?_⟩
  intro r
  rw [un,(prefix_iff arr hk hn).mp read]
  constructor
  · rintro (⟨i,ik,h⟩|h)
    · exact ⟨i,(V.mem_succ _ _).mpr (.inl ik),h⟩
    · exact ⟨k,(V.mem_succ _ _).mpr (.inr rfl),h⟩
  · rintro ⟨i,ik,h⟩
    rcases (V.mem_succ _ _).mp ik with m|rfl
    · exact .inl ⟨i,m,h⟩
    · exact .inr h

theorem diagonal (cl : FieldOf V j x c) (arr : ArrayOf V w c)
    (inc : ∀ i, V.mem i V.omega → Inc V.toSets (V.app w i)) :
    ∃ p, V.Map p V.omega c ∧ Inc V.toSets p ∧
      ∀ n, V.mem n V.omega → ∀ r, V.mem r (V.app p n) ↔
        ∃ i, V.mem i (V.succ n) ∧ V.mem r (V.app (V.app w i) n) := by
  obtain ⟨R,h⟩ := V.relate V.omega c (V.env w)
    (fun z => ∃ k, k = V.succ (z 0) ∧ Prefix V (z 2) (z 0) k (z 1)) (by unfold Prefix; sets16410)
  obtain ⟨p,m,sel⟩ := select h (by
    intro i hi
    obtain ⟨a,ha,pr⟩ := prefix_exists cl arr hi _ (V.laws.infinity.1.2 _ hi)
    exact ⟨a,ha,_,rfl,pr⟩)
  have read (n) (hn : V.mem n V.omega) : ∀ r, V.mem r (V.app p n) ↔
      ∃ i, V.mem i (V.succ n) ∧ V.mem r (V.app (V.app w i) n) := by
    obtain ⟨k,e,pr⟩ := sel _ hn
    change k = V.succ n at e
    subst k
    exact (prefix_iff arr (V.laws.infinity.1.2 _ hn) hn).mp pr
  refine ⟨p,m,?_,read⟩
  intro n hn r h
  obtain ⟨i,hi,m⟩ := (read _ hn _).mp h
  have sn := V.laws.infinity.1.2 _ hn
  exact (read _ sn _).mpr ⟨i,(V.mem_succ _ _).mpr (.inl hi),inc _ (V.omega_ord.1 _ sn _ hi) _ hn _ m⟩

theorem lift_inc (m : V.Map p V.omega c) (inc : Inc V.toSets p)
    (hn : V.mem n V.omega) (hi : V.mem i (V.succ n)) :
    V.sub (V.app p i) (V.app p n) := by
  rcases (V.mem_succ _ _).mp hi with h|rfl
  · exact inc_all (V := V) m inc hn h
  · exact fun _ h => h

theorem bound_two (hi : V.mem i V.omega) (hn : V.mem n V.omega) :
    ∃ k, V.mem k V.omega ∧ V.mem i (V.succ k) ∧ V.mem n (V.succ k) := by
  rcases V.omega_ord.2.2 _ _ hi hn with eq|l|r
  · exact ⟨n,hn,(V.mem_succ _ _).mpr (.inr eq),(V.mem_succ _ _).mpr (.inr rfl)⟩
  · exact ⟨n,hn,(V.mem_succ _ _).mpr (.inl l),(V.mem_succ _ _).mpr (.inr rfl)⟩
  · exact ⟨i,hi,(V.mem_succ _ _).mpr (.inr rfl),(V.mem_succ _ _).mpr (.inl r)⟩

end
end IU11121.ProductSpace

