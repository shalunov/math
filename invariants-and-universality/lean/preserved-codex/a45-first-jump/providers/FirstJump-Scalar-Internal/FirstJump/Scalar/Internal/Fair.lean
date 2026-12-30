import FirstJump.Scalar.Internal.Mass
import RR.ModelPairSplit
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Scalar.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal.Rounding RR.Internal.Energy RR.Internal.Cubical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {Γ : Type u} {A : Ctx M Γ} {i j k l : Γ → N M}
variable {a b c d e f g h m n p q r s t x y z u₀ v₀ : N M}
variable {X Y Z R T W V U : Real M}

open RR.Internal.Listing.Lottery (pile pileD copies_card pile_iff)
variable {P Q : Real M → Prop} {F G : N M → Prop} {i₀ j₀ k₀ l₀ : N M}

open RR.Internal.Listing.Lottery.Shift.Energy (join_agree agree_parts)

def evenTape (R : Real M) := tape (fun i => bit R (ev i))
def oddTape (R : Real M) := tape (fun i => bit R (S (ev i)))

theorem evenD {r : Γ → Real M} (v : RV A r) : RV A (fun z => evenTape (r z)) := by
  apply FnV.tape
  let i := Num.norm (V.last A)
  exact bitD v.up (i.add i)

theorem oddD {r : Γ → Real M} (v : RV A r) : RV A (fun z => oddTape (r z)) := by
  apply FnV.tape
  let i := Num.norm (V.last A)
  exact bitD v.up (i.add i).s

theorem recover_pair (R : Real M) : join (evenTape R) (oddTape R) = R := by
  apply Real.by_bit
  let j := Num.norm (V.root M)
  have a : Inside (fun i => bit R (ev i)) := graph_exists (bitD (RV.const _) (j.add j))
  have b : Inside (fun i => bit R (S (ev i))) := graph_exists (bitD (RV.const _) (j.add j).s)
  intro i
  rcases parity i with ⟨k,h|h⟩
  · rw [h,ev,(join_spec _ _ k).1,evenTape,a.bit_tape,bit_bool];rfl
  rw [h,ev,(join_spec _ _ k).2,oddTape,b.bit_tape,bit_bool];rfl

theorem unpair (X Y : Real M) : evenTape (join X Y) = X ∧ oddTape (join X Y) = Y :=
  RR.Internal.Listing.Lottery.join_inj (recover_pair _)

theorem pair_agreement (v : Agree X Y (ev n)) :
    Agree (evenTape X) (evenTape Y) n ∧ Agree (oddTape X) (oddTape Y) n :=
  agree_parts (by rw [recover_pair,recover_pair];exact v)

def PairRanks (P : Real M → Prop) (n z : N M) :=
  ∃ X Y, z = cp (rank X n) (rank Y n) ∧ P (join X Y)

theorem pairRanksD (p : Region M P) (n : N M) : LocalPred M (PairRanks P n) := by
  intro Γ A i z
  apply D.exR;apply D.exR
  let x := (RV.view (V.last A)).up
  let y := RV.view (V.last A.up)
  exact (z.up.up.eq ((rankD x (Num.const _)).cp (rankD y (Num.const _)))).and (p (x.join y))

def readPair (n w : N M) :=
  cp (rank (evenTape (sample w)) n) (rank (oddTape (sample w)) n)

theorem readPair_cyl (n : N M) (X : Real M) :
    readPair n (Cyl X (ev n)) = cp (rank (evenTape X) n) (rank (oddTape X) n) := by
  have a := pair_agreement (agreeCyl (sample_mem (Cyl X (ev n))))
  rw [readPair,rank_agree a.1,rank_agree a.2]

theorem pairRanks_card (p : Region M P) (n : N M) : Card (PairRanks P n) (size P (ev n)) := by
  let x := sampleD (Num.norm (V.root M))
  have d : Inside (readPair n) := graph_exists ((rankD (evenD x) (Num.const _)).cp
    (rankD (oddD x) (Num.const _)))
  apply (size_card p _).map d
  · rintro _ _ ⟨X,rfl,_⟩ ⟨Y,rfl,_⟩ e
    rw [readPair_cyl,readPair_cyl] at e
    obtain ⟨a,b⟩ := cp_inj e
    have u := join_agree (agreeCyl (by rw [rank_inj a];exact own _ _ :
        InCyl (evenTape Y) (Cyl (evenTape X) n)))
      (agreeCyl (by rw [rank_inj b];exact own _ _ : InCyl (oddTape Y) (Cyl (oddTape X) n)))
    rw [recover_pair,recover_pair] at u
    exact cyl_eq u
  intro i
  constructor
  · rintro ⟨X,Y,rfl,h⟩
    refine ⟨_,⟨join X Y,rfl,h⟩,?_⟩
    rw [readPair_cyl,(unpair _ _).1,(unpair _ _).2]
  rintro ⟨_,⟨X,rfl,h⟩,rfl⟩
  exact ⟨_,_,readPair_cyl _ _,by rw [recover_pair];exact h⟩

def CopiesOf (a : N M) (F : N M → Prop) := pile a (fun _ => F)
theorem copiesD (a : N M) (u : LocalPred M F) : LocalPred M (CopiesOf a F) :=
  fun i => pileD (R:=fun _ => F) (fun _ y => u y) (Num.const a) i
theorem copies (a : N M) (u : LocalPred M F) (v : Card F m) :
    Card (CopiesOf a F) (a ⊠ m) := by
  rw [times_comm];exact copies_card u v a

theorem independent_counts (p : Region M P) (q : Region M Q) (n : N M) :
    size (fun r => P (evenTape r) ∧ Q (oddTape r)) (ev n) = size P n ⊠ size Q n := by
  let A := fun r => P (evenTape r) ∧ Q (oddTape r)
  have d : Region M A := fun r => (p (evenD r)).and (q (oddD r))
  obtain ⟨f,t⟩ := ranks_card p n
  have v := copies (size P n) (ranksD q n) (ranks_card q n)
  refine (pairRanks_card d n).eq ?_
  let z := Num.norm (V.root M)
  apply v.map (f:=fun x => cp (val M f (lo x)) (hi x))
    (graph_exists ((Num.val (V.const f) z.lo).cp z.hi))
  · rintro _ _ ⟨i,j,k,_,rfl⟩ ⟨l,r,s,_,rfl⟩ e
    simp only [lo_cp,hi_cp] at e
    obtain ⟨g,rfl⟩ := cp_inj e
    rw [t.1 _ _ k s g]
  intro z
  constructor
  · rintro ⟨X,Y,rfl,h⟩
    unfold A at h
    rw [(unpair _ _).1,(unpair _ _).2] at h
    obtain ⟨s,y,e⟩ := (t.2 _).mp ⟨X,h.1,rfl⟩
    exact ⟨cp s (rank Y n),⟨_,_,y,⟨Y,h.2,rfl⟩,rfl⟩,by simp only [lo_cp,hi_cp,e]⟩
  rintro ⟨_,⟨i,_,h,⟨Y,b,rfl⟩,rfl⟩,rfl⟩
  obtain ⟨X,l,e⟩ := t.has h
  refine ⟨X,Y,by simp only [lo_cp,hi_cp,e],?_⟩
  unfold A
  rw [(unpair _ _).1,(unpair _ _).2]
  exact ⟨l,b⟩

end FirstJump.Scalar.Internal
