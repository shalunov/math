import MartinLR.Prefixed
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Replay
open Classical Computes Hyp
open FirstJump.Internal (AboveJump Shared Cofinal cone_cofinal)
open Signed Distribution
open FirstJump.Coding.Internal (Majorant clock v)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Minima.Internal (RandomMinimum)
universe u
variable {M : Model.{u}} {w x y z r s t m P K : Real M} {i j k l d n e g : N M}
variable {Γ : Type u} {A : Ctx M Γ} {X Y Z : Γ → Real M} {I J : Γ → N M}
variable {F : Real M → M.obj} {f h : Fn M}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
theorem initial_bits (m : Real M) (j : N M) :
    bit (join (first m) (rest m)) (Wang.initial j) = bit m j := by
  unfold Wang.initial firstAddress
  rcases casesN (lo j) with e|⟨i,e⟩
  · rw [ite_eq_left e,ev,(join_spec _ _ _).1,first_bit,←e,Wang.lohi]
  rw [e,ite_eq_right (sn _),pred_s,ev,(join_spec _ _ _).2,rest_bit,←e,Wang.lohi]

theorem split_mark (k : Full K) (p : Marks.RandomMark x (bits (onePlus K)) m) :
    Marks.RandomMark x (sumOrd (natural M) (bits K)) (join (first m) (rest m)) := by
  have d : Computes (bit x) Wang.initial := first_addressPC _
  have s (i : N M) : ∃ j, Wang.initial j = i := by
    obtain ⟨l,n,e⟩ := first_address_onto i
    exact ⟨cp l n,by rw [Wang.initial,lo_cp,hi_cp];exact e⟩
  have o (i j) : Lt (sumOrd (natural M) (bits K)) (Wang.initial i) (Wang.initial j) ↔
      Lt (bits (onePlus K)) i j := by
    rw [bit_order];exact first_address_order k _ _ _ _
  have a := bits_full (first_full k)
  have inj (i j : N M) (t : Wang.initial i = Wang.initial j) : i = j := by
    apply Classical.byContradiction
    intro n
    have h (i j) (u : Wang.initial i = Wang.initial j) (v : Lt (bits (onePlus K)) i j) :
        False := by
      have y := (o i j).mpr v
      rw [u] at y
      exact a.1.1.2.1 _ ((o j j).mp y)
    exact (a.1.1.2.2.2 _ _ (a.2.1 i) (a.2.1 j) n).elim (h _ _ t) (h _ _ t.symm)
  obtain ⟨q,c,b,r⟩ := Wang.invert d s inj
  have e : join (first m) (rest m) = Wang.image q m := by
    apply Real.by_bit
    intro i
    rw [Wang.image_bit c.1,←initial_bits m (q i),r]
  rw [e]
  refine (Wang.reindex (sum_full (natFull _) (bits_full k)) c
    (fun i => ⟨_,b i⟩) ?_ p).1
  intro i j
  rw [←o,r,r]

end MartinLR.Replay
