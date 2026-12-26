import IU892CardArithmetic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w a b : X}
variable (Z : ZF X) (hw : Omega w)
local notation "B" => native Z hw

theorem cards_le {i j : N B} (h : CardAs i.v a) (l : CardAs j.v b) (e : Emb a b) :
    i ≤ j :=
  emb_nat Z hw i.ok j.ok (((forward h).trans Z e).trans Z (emb_back Z l))

theorem cards_eq {i j : N B} (h : CardAs i.v a) (l : CardAs j.v a) : i = j :=
  IU823FO.anti (cards_le Z hw h l (emb_of_sub Z (BM.sub_refl _)))
    (cards_le Z hw l h (emb_of_sub Z (BM.sub_refl _)))

theorem sum_read (k m n : N B) (h : SumNat k.v m.v n.v) : k = plus m n := by
  obtain ⟨z,o,t,p,q,r,f,hz,ho,ht,hp,hq,g,hf,i,s⟩ := h
  have cp := row_card Z (One.single (o:=o) ⟨z,hz,ho⟩ hz Z) (card_identity Z m.v) hp
  have cq := row_card Z ht (card_identity Z n.v) hq
  refine cards_eq Z hw (a:=r) ⟨f,hf,i,s⟩ (cards_add Z hw m n cp cq ?_ g)
  intro x l u
  obtain ⟨y,_,yo,_,h⟩ := (hp x).mp l
  obtain ⟨v,_,vt,_,e⟩ := (hq x).mp u
  exact Z.irrefl o (((h.inj e).1.trans ((ht _).mp vt)) ▸ yo)

theorem sum_write (m n : N B) : SumNat (plus m n).v m.v n.v := by
  obtain ⟨k,kw,s⟩ := SumNat.existsIn Z hw m.ok n.ok
  rw [← sum_read Z hw ⟨k,kw⟩ m n s]
  exact s

theorem card_cmp {i j : N B} (h : CardAs i.v a) (l : CardAs j.v b) :
    Smaller a b ↔ i < j := by
  constructor
  · intro k
    rcases IU823FO.split_lt i j with t|e
    · exact t
    have s : Sub j.v i.v := by
      rcases e with rfl|v
      · exact BM.sub_refl _
      · exact hw.transitive Z i.ok _ v
    exact (no_smaller Z hw i.ok h (((emb_back Z l).trans Z (emb_of_sub Z s)).trans Z (forward h)) k).elim
  · intro t
    by_contra n
    exact IU823FO.nlt (cards_le Z hw l h (reverse_emb Z hw i.ok j.ok h l n)) t

theorem rat_cmp (i j k l : N B) :
    RatLess i.v j.v k.v l.v ↔ times i l < times k j := by
  constructor
  · rintro ⟨a,b,A,C,h⟩
    exact (card_cmp Z hw (cards_times Z hw i l (card_identity Z _) (card_identity Z _) A)
      (cards_times Z hw k j (card_identity Z _) (card_identity Z _) C)).mp h
  · intro h
    obtain ⟨a,A⟩ := Z.product i.v l.v
    obtain ⟨b,C⟩ := Z.product k.v j.v
    exact ⟨a,b,A,C,(card_cmp Z hw
      (cards_times Z hw i l (card_identity Z _) (card_identity Z _) A)
      (cards_times Z hw k j (card_identity Z _) (card_identity Z _) C)).mpr h⟩

#print axioms rat_cmp
#print axioms sum_read
end IU892Transfer
