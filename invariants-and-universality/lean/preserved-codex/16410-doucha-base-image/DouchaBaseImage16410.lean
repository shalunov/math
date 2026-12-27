import DouchaSignedSquare16410

/-! The literal base-image test in the existing signed-word charts.
A word is already reduced in the ambient chart, and the inclusion
uses the exact same internal set-coded word object. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

namespace IU16410.DouchaMixed
open ZFCModel FreeWord
variable {M : ZFCModel.{0}}

/-- Independent of the choice of the actual signed-letter graph:
the sign is unchanged and the underlying generator is in the base. -/
theorem literal_signed_letter_iff {A S opp a t : M.obj} (P : Signed M A S opp) :
    M.mem (M.ordered a t) S ↔ M.mem a A ∧ M.mem t M.two := by
  constructor
  · intro h
    obtain ⟨b,u,hb,hu,e⟩ := (P.letters _).mp h
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    exact ⟨hb,hu⟩
  · rintro ⟨ha,ht⟩
    exact (P.letters _).mpr ⟨a,t,ha,ht,rfl⟩

/-- A first-order test on the actual word graph, with no ambient
enumeration or metatheoretic finiteness assumption. -/
def SignedLettersIn (M : ZFCModel.{0}) (l n S : M.obj) : Prop :=
  ∀ i a, M.mem i n → M.atPair l i a → M.mem a S

theorem dSignedLettersIn (M : ZFCModel.{0}) (l n S : Nat) :
    M.D (fun s => SignedLettersIn M (s l) (s n) (s S)) := by
  unfold SignedLettersIn
  sets16410

theorem signed_letters_in_iff_read {l n S T : M.obj} (L : M.Map l n T) :
    SignedLettersIn M l n S ↔ ∀ i, M.mem i n → M.mem (M.app l i) S := by
  constructor
  · exact fun h i hi => h i _ hi (L.2 i hi).2
  · intro h i a hi read
    exact (map_at L read) ▸ h i hi

/-- Downward reflection of literal reduced words to a signed
subalphabet when every actual graph value belongs to it. -/
theorem base_word_code_iff {A B S T p q n l : M.obj}
    (P : Signed M A S p) (Q : Signed M B T q) (sub : M.sub A B)
    (hn : M.mem n M.omega) (L : M.Map l n T) (red : Reduced M q l) :
    Code M S M.omega p (M.ordered n l) ↔ SignedLettersIn M l n S := by
  constructor
  · intro h
    have F := (code_read.mp h).2.1
    exact fun i a _ hit => (pair_domain F hit).2
  · intro h
    have F : M.Map l n S := ⟨L.1,fun i hi => ⟨h i _ hi (L.2 i hi).2,(L.2 i hi).2⟩⟩
    refine code_read.mpr ⟨hn,F,fun i j x y e ix jy bad => ?_⟩
    have hx := (pair_domain F ix).2
    have same := P.same_flip Q sub hx
    have hit : M.atPair q x y :=
      (same.symm.trans (map_at P.map bad)) ▸ (Q.map.2 x (P.subletters Q sub _ hx)).2
    exact red i j x y e ix jy hit

/-- Exact same-object readback for an existing inclusion graph. -/
theorem signed_base_image_iff {A B f n l : M.obj}
    (Base : SignedGroupChart M A) (Ambient : SignedGroupChart M B) (sub : M.sub A B)
    (emb : Embedding Base.group Ambient.group f)
    (literal : ∀ w, M.mem w Base.group.carrier → M.app f w = w)
    (hn : M.mem n M.omega) (L : M.Map l n Ambient.letters)
    (red : Reduced M Ambient.opposite l) :
    (∃ w, M.mem w Base.group.carrier ∧ M.atPair f w (M.ordered n l)) ↔
      SignedLettersIn M l n Base.letters := by
  have h := base_word_code_iff Base.signed Ambient.signed sub hn L red
  constructor
  · rintro ⟨w,hw,hit⟩
    have e := (literal w hw).symm.trans (map_at emb.1.1 hit)
    exact h.mp ((Base.word_iff _).mp (e ▸ hw))
  · intro all
    have hw := (Base.word_iff _).mpr (h.mpr all)
    have hit := (emb.1.1.2 _ hw).2
    rw [literal _ hw] at hit
    exact ⟨_,hw,hit⟩

/-- The previously constructed inclusion is supplied, rather than
assumed. The single exact graph works for every reduced ambient word. -/
theorem actual_signed_base_image {A B : M.obj}
    (Base : SignedGroupChart M A) (Ambient : SignedGroupChart M B) (sub : M.sub A B) :
    ∃ f, Embedding Base.group Ambient.group f ∧
      (∀ w, M.mem w Base.group.carrier → M.app f w = w) ∧
      ∀ n l, M.mem n M.omega → M.Map l n Ambient.letters → Reduced M Ambient.opposite l →
        ((∃ w, M.mem w Base.group.carrier ∧ M.atPair f w (M.ordered n l)) ↔
          ∀ i, M.mem i n → M.mem (M.app l i) Base.letters) := by
  obtain ⟨f,emb,literal⟩ := signed_chart_inclusion Base Ambient sub
  exact ⟨f,emb,literal,fun _ _ hn L red =>
    (signed_base_image_iff Base Ambient sub emb literal hn L red).trans (signed_letters_in_iff_read L)⟩

end IU16410.DouchaMixed
