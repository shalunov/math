import IU13BRealEnumeration

/-! The same maximal antichain and enumeration survive every first
generic over this ground through the strengthened condition. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}

variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
  {K : Set P.Conditions} {F : C → C}

theorem legal_equiv (A : Assigned P) (B : ModelsGround M) (U : SequenceFragment M)
    (H : ModelsSeparation M) (hg : Generic P K) (b : Second) :
    Allowed (extension P K) b ↔ Allowed M b :=
  ⟨fun l x hx => (no_new_tape P A B U H hg x).mp (l x hx),
    fun l x hx => (no_new_tape P A B U H hg x).mpr (l x hx)⟩

theorem compatible_of {W : Z} {b c : Second} (l : Allowed W b) (r : Allowed W c)
    (h : Agree F b c) : Compatible W F b c := by
  classical
  obtain ⟨t,x,y⟩ := h
  exact ⟨⟨t.s,b.H ∪ c.H⟩,fun z k => (Finset.mem_union.mp k).elim (l z) (r z),
    ⟨x.1,Finset.subset_union_left,x.2.2⟩,y.1,Finset.subset_union_right,y.2.2⟩

theorem stability (A : Assigned P) (B : ModelsGround M) (U : SequenceFragment M)
    (H : ModelsSeparation M) (hg : Generic P K) (u : Align P K F)
    {Y : Z} (anti : Anti (extension P K) F Y) {a : Assignment}
    (ka : Carries P K a) (cov : Covers a Y) (safe : Safe M a Y)
    {J : Set P.Conditions} (hj : Generic P J) (ja : Carries P J a)
    {L : C → C} (v : Align P J L) :
    Y ∈ M → Y ∈ extension P J ∧ Anti (extension P J) L Y ∧ Predense (extension P J) L Y := by
  intro hy
  have sub : Y ⊆ seconds (extension P J) := by
    intro z hz
    obtain ⟨b,rfl⟩ := mem_range.mp (anti.1 hz)
    exact second_iff.mpr ((legal_equiv A B U H hj _).mpr
      ((legal_equiv A B U H hg _).mp b.property))
  refine ⟨ground_subset_extension P (B.checkFragment P) hj hy,⟨sub,?_⟩,?_⟩
  · have eq (b) (m : sndCode b ∈ Y) : ∀ x ∈ b.H, L x = F x := fun x hx =>
      (respects_change (respects_of v ja) (b := b) (cov b m) x hx).trans
        (respects_change (respects_of u ka) (b := b) (cov b m) x hx).symm
    rintro b c m n ⟨t,_,l,r⟩
    exact anti.2 b c m n (compatible_of (second_iff.mp (anti.1 m)) (second_iff.mp (anti.1 n))
      ⟨t,l.change (eq _ m),r.change (eq _ n)⟩)
  · intro b hb
    have l := (legal_equiv A B U H hj _).mp hb
    have w (x) (hx : x ∈ b.H) : tape (L x) ∈ M := by
      obtain ⟨z,k,h⟩ := mem_sUnion.mp ((v x _).mpr ⟨l x hx,rfl⟩)
      obtain ⟨p,rfl⟩ := mem_range.mp k
      exact (old_pair P p.val h).2
    obtain ⟨c,n,t⟩ := safe _ l L (respects_of v ja) w
    exact ⟨_,n,compatible_of hb (second_iff.mp (sub n)) t⟩

theorem maximal (hc : carrier number (stock A B U V) ∈ M)
    (ho : order number (stock A B U V) ∈ M) (H : ModelsSeparation M)
    (sep : Separates M) (rep : Replaces M)
    (hg : Generic P K) (u : Align P K F)
    {Y : Z} (hy : Y ∈ extension P K) (anti : Anti (extension P K) F Y)
    (pred : Predense (extension P K) F Y) :
    Y ∈ M ∧ ∃ v : ℕ → Second,
      range (sndCode ∘ v) = Y ∧ seqCode (sndCode ∘ v) ∈ M ∧ tape (serial v) ∈ M ∧
      (∀ w, serial w = serial v → w = v) ∧
      ∃ a, Carries P K a ∧ Covers a Y ∧ Safe M a Y ∧
        ∀ J : Set P.Conditions, Generic P J → Carries P J a →
          ∀ L, Align P J L →
            Y ∈ extension P J ∧ Anti (extension P J) L Y ∧ Predense (extension P J) L Y := by
  obtain ⟨m,b,k,l⟩ := old_anti hc H sep hg u hy anti
  obtain ⟨a,ka,_,cov,safe⟩ := nonfailure hc ho sep hg u m anti.1 pred k l
  let first : Second := ⟨⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩,∅⟩
  obtain ⟨_,w,_⟩ := pred first (by simp [Allowed,first])
  obtain ⟨f,hf,rfl⟩ := enumerate_anti P B U sep m anti w
  have get (n : ℕ) : ∃ c, sndCode c = f n := by
    obtain ⟨c,e⟩ := mem_range.mp (anti.1 (mem_range.mpr ⟨n,rfl⟩))
    exact ⟨_,e⟩
  choose v e using get
  have eq : sndCode ∘ v = f := funext e
  have code : seqCode (sndCode ∘ v) ∈ M := eq.symm ▸ hf
  exact ⟨m,v,congrArg ZFSet.range eq,code,serial_mem ⟨M,P,B,U⟩ sep rep code,
    fun _ h => serial_inj h,a,ka,cov,safe,fun _ hj ja _ va =>
      stability A B U H hg u anti ka cov safe hj ja va m⟩

end IU13B.Factor
