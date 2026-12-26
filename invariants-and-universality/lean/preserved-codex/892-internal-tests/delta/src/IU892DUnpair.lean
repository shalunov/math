import IU892DGrouped

/-! Unpack one graph of finite nonempty lists into a bank indexed
first by budget and then by level. Both lookups return the original
list, including any repeated positions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

open Paste Grouped
variable {w J F : M}

theorem unpair_bank (Z : ZF M) (hw : Omega w) (hJ : Paste.ListsPairs J w)
    (inj : InjectiveOn J) (hF : Graph F w)
    (lens : ∀ i s, Get F i s → ∃ b, b ∈ₘ w ∧ Positive b ∧ Graph s b) :
    ∃ A, BankAt A w ∧ ∀ i d k s, Paste.PairAt J i d k → (ListAt A d k s ↔ Get F i s) := by
  -- The index bijection already contains all domain facts needed here.
  have _ := hw
  have row (d : M) (hd : d ∈ₘ w) : ∃! R, Slice R F J d w := by
    obtain ⟨R,hR,he⟩ := Grouped.build Z w (fun e =>
      ∃ i, PairAt (e (par J)) i (e (par d)) (e fstV) ∧ Get (e (par F)) i (e sndV))
      (by apply D.ex; apply D.conj; apply dPairAt; apply D.Get) (by
        intro k hk
        obtain ⟨i,hi⟩ := hJ.hit Z hd hk
        obtain ⟨_,hp,_⟩ := id hi
        obtain ⟨s,hs⟩ := hF.2.1 i (hJ.1.domain hp)
        refine ⟨s,⟨i,hi,hs⟩,?_⟩
        rintro t ⟨j,hj,ht⟩
        have e := index_unique Z inj hj hi
        subst j
        exact hF.2.2 _ _ _ ht hs)
    change ∀ k s, Get R k s → ∃ i, PairAt J i d k ∧ Get F i s at he
    refine ⟨R,⟨hR,?_⟩,?_⟩
    · intro i k s hi hs
      obtain ⟨p,hp,hop⟩ := id hi
      obtain ⟨d',k',_,hk',hop'⟩ := (hJ.2 p).mp ⟨i,hp⟩
      have hk : k ∈ₘ w := (hop'.inj hop).2 ▸ hk'
      obtain ⟨t,ht⟩ := hR.2.1 k hk
      obtain ⟨j,hj,ht'⟩ := he _ _ ht
      have e := index_unique Z inj hj hi
      subst j
      exact hF.2.2 _ _ _ ht' hs ▸ ht
    · intro S hS
      apply Z.mapExt hS.1 hR
      intro k _ s t hs ht
      obtain ⟨i,hi,ht'⟩ := he _ _ ht
      exact hS.1.2.2 _ _ _ hs (hS.2 _ _ _ hi ht')
  obtain ⟨A,hA,hrow⟩ := Grouped.build Z w (fun e =>
    Slice (e sndV) (e (par F)) (e (par J)) (e fstV) (e (par w)))
    (by apply sliceD) row
  change ∀ d R, Get A d R → Slice R F J d w at hrow
  have read (i d k s : M) (hi : PairAt J i d k) : ListAt A d k s ↔ Get F i s := by
    obtain ⟨p,hp,hop⟩ := id hi
    constructor
    · rintro ⟨R,hR,hs⟩
      obtain ⟨t,ht⟩ := hF.2.1 i (hJ.1.domain hp)
      have hr := hrow d R hR
      exact hr.1.2.2 _ _ _ (hr.2 _ _ _ hi ht) hs ▸ ht
    · intro hs
      obtain ⟨d',_,hd',_,hop'⟩ := (hJ.2 p).mp ⟨i,hp⟩
      have hd : d ∈ₘ w := (hop'.inj hop).1 ▸ hd'
      obtain ⟨R,hR⟩ := hA.2.1 _ hd
      exact ⟨R,hR,(hrow d R hR).2 _ _ _ hi hs⟩
  refine ⟨A,⟨hA,fun d R h => (hrow d R h).1,?_⟩,read⟩
  rintro d k s ⟨R,hR,hs⟩
  obtain ⟨i,hi⟩ := hJ.hit Z (hA.domain hR) ((hrow _ _ hR).1.domain hs)
  exact lens i s ((read i d k s hi).mp ⟨R,hR,hs⟩)

#check unpair_bank
#print axioms unpair_bank
end IU.SmallTests
