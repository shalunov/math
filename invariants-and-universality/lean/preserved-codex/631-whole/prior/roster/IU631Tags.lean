import IU631Reals
open IU16410 IU823FO
open IU823 (U TransitiveZF RealM om)
open IU1082 (nat real)
open IU631 (C Q K X Tag QuotM q)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631FO
universe u
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
namespace Iso
variable (I : Iso M Z)
variable {κ : Ordinal.{0}} {b : Tag κ → ℕ} {w : U}
variable (h : κ.toZFSet ∈ L)


def tag (a : Tag κ) : M.obj := I.inn ((K Z h).mem a)

theorem tagOut (a : Tag κ) : I.out (I.tag h a) = (K Z h).c a := I.back _

theorem tagInj : Function.Injective (I.tag h) := by
  intro a c e
  exact IU631.ki Z h (by rw [← I.tagOut,← I.tagOut,e])

theorem tags (x : M.obj) : M.mem x (I.inn h) ↔ ∃ a, x = I.tag h a := by
  rw [I.elem,I.back]
  change I.out x ∈ (K Z h).set ↔ _
  rw [(K Z h).spec]
  exact ⟨fun ⟨a,p⟩ => ⟨a,I.inj (p.symm.trans (I.tagOut h a).symm)⟩,by
    rintro ⟨a,rfl⟩
    exact ⟨a,(I.tagOut _ _).symm⟩⟩

theorem linear : Linear M (I.inn h) := by
  intro x y hx hy
  obtain ⟨a,rfl⟩ := (I.tags h _).mp hx
  obtain ⟨c,rfl⟩ := (I.tags h _).mp hy
  rw [I.elem,I.elem,I.tagOut,I.tagOut]
  rcases lt_trichotomy a.val c.val with e|e|e
  · exact Or.inl (Ordinal.toZFSet_mem_toZFSet_iff.mpr e)
  · exact Or.inr (Or.inl (congrArg _ (Subtype.ext e)))
  · exact Or.inr (Or.inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr e))

theorem readOut {F x y : M.obj}
    (spec : ∀ t, ZFSet.pair (I.out x) t ∈ I.out F ↔ t = I.out y) :
    read M F x = y := by
  have k (z) : M.atPair F x z ↔ z = y := by
    unfold Sets.atPair
    rw [I.elem,I.ordered,spec,I.inj.eq_iff]
  exact pick_spec ((k y).mpr rfl) fun _ g => (k _).mp g

theorem blocks (hb : IU823.Num (K Z h) b) :
    ∃ B, ∀ a, block M B (I.tag h a) = liftN (b a) := by
  obtain ⟨g,hg,spec⟩ := hb
  refine ⟨I.inn hg,fun a => ?_⟩
  have eq : read M (I.inn hg) (I.tag h a) = (liftN (M:=M) (b a)).v := by
    apply I.readOut
    intro t
    rw [I.tagOut,I.back,I.lift]
    exact spec a t
  rw [block,eq,asN_v]

theorem tagImage {T : Set (Tag κ)} (full : IU631.Full (K Z h) T) :
    ∃ E, TagEmbedding M (I.inn h) E ∧
      ∀ a, Retained M (I.inn h) E (I.tag h a) ↔ a ∈ T := by
  obtain ⟨e,⟨g,hg,spec⟩,inj,rfl⟩ := full
  let F := I.inn hg
  have ef (a) : read M F (I.tag h a) = I.tag h (e a) := by
    apply I.readOut
    intro t
    unfold F
    rw [I.tagOut,I.tagOut,I.back]
    exact spec a t
  obtain ⟨E,u⟩ := replace (I.inn h) ((V.root M).ord ((V.const F).rd (V.root M)))
  have formula (t) :
      M.mem t E ↔ ∃ x, M.mem x (I.inn h) ∧ t = M.ordered x (read M F x) := u t
  have re (x) (hx : M.mem x (I.inn h)) : read M E x = read M F x := by
    apply pick_spec (p:=M.atPair E x) ((formula _).mpr ⟨x,hx,rfl⟩)
    intro y hy
    obtain ⟨v,_,ev⟩ := (formula _).mp hy
    obtain ⟨rfl,r⟩ := op_inj (M:=M) ev
    exact r
  refine ⟨E,⟨?_,?_,?_⟩,?_⟩
  · intro t
    rw [formula]
    exact exists_congr fun x => and_congr_right fun hx => by rw [re x hx]
  · intro x hx
    rw [re _ hx]
    obtain ⟨a,rfl⟩ := (I.tags _ _).mp hx
    exact (I.tags _ _).mpr ⟨_,ef _⟩
  · intro x y hx hy
    rw [re _ hx,re _ hy]
    obtain ⟨a,rfl⟩ := (I.tags _ _).mp hx
    obtain ⟨c,rfl⟩ := (I.tags _ _).mp hy
    rw [ef,ef]
    exact fun q => congrArg _ (inj (I.tagInj h q))
  · intro a
    constructor
    · rintro ⟨x,hx,eq⟩
      rw [re _ hx] at eq
      obtain ⟨c,rfl⟩ := (I.tags _ _).mp hx
      exact ⟨c,I.tagInj h ((ef c).symm.trans eq.symm)⟩
    · rintro ⟨c,rfl⟩
      have hc := (I.tags h (I.tag h c)).mpr ⟨c,rfl⟩
      exact ⟨_,hc,by rw [re _ hc,ef]⟩

end Iso
end IU631FO
