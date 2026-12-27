import IU13BCombining
import IU13BSecondGeneric

/-! The carrier and order of the second forcing in the first extension.
Both are values of names fixed before the first filter is chosen. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}


def seconds (W : Z) := range fun b : {b : Second // Allowed W b} => sndCode b.val

def comparisons (W : Z) (F : C → C) :=
  range fun t : {t : Second × Second // Allowed W t.1 ∧ Allowed W t.2 ∧ t.1.Ext F t.2} =>
    pair (sndCode t.val.1) (sndCode t.val.2)

theorem second_iff {W : Z} {b : Second} : sndCode b ∈ seconds W ↔ Allowed W b := by
  constructor
  · intro h
    obtain ⟨t,e⟩ := mem_range.mp h
    exact snd_inj e ▸ t.property
  · exact fun h => mem_range.mpr ⟨⟨b,h⟩,rfl⟩

theorem compare_iff {W : Z} {F : C → C} {b c : Second} (m : Allowed W b) (n : Allowed W c) :
    pair (sndCode b) (sndCode c) ∈ comparisons W F ↔ b.Ext F c := by
  constructor
  · intro h
    obtain ⟨t,e⟩ := mem_range.mp h
    obtain ⟨l,r⟩ := pair_inj.mp e
    rw [← snd_inj l,← snd_inj r]
    exact t.property.2.2
  · exact fun h => mem_range.mpr ⟨⟨(b,c),m,n,h⟩,rfl⟩

variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
  {K : Set P.Conditions} {F : C → C}

theorem legal_of (B : ModelsGround M) (hg : Generic P K)
    (u : Align P K F) {p : R} (k : Carries P K p.a) :
    Allowed (extension P K) p.b := fun _ h =>
  ground_subset_extension P (B.checkFragment P) hg (u.value k (p.data h)).1

theorem legal_to (A : Assigned P) (B : ModelsGround M) (U : SequenceFragment M)
    (D : ModelsSeparation M) (hg : Generic P K) (u : Align P K F)
    {b : Second} (l : Allowed (extension P K) b) :
    ∃ p : R, Carries P K p.a ∧ p.b = b := by
  obtain ⟨a,k,m⟩ := cover_inputs A hg u (H := b.H) (fun x hx =>
    (no_new_real P A B U D hg (tape_subset x)).mp (l x hx))
  exact ⟨⟨a,b,fun x h => by rw [m x h]; simp⟩,k,rfl⟩

theorem carries_eq {a : Assignment} {q : P.Conditions} (k : q ∈ K) (e : graph a = q.val) :
    Carries P K a := by
  have m : graph a ∈ P.carrier := e.symm ▸ q.property
  exact ⟨m,by rw [show (⟨graph a,m⟩ : P.Conditions) = q from Subtype.ext e]; exact k⟩

theorem data_in {p : R} (h : Carries P K p.a) :
    ∃ a ∈ K, pair a.val (sndCode p.b) ∈ carrier number (stock A B U V) := by
  obtain ⟨m,k⟩ := h
  exact ⟨_,k,@cpair (stock A B U V) p m⟩

theorem carrier_equiv (D : ModelsSeparation M) (hg : Generic P K) (u : Align P K F) (z : Z) :
    z ∈ seconds (extension P K) ↔
      ∃ a ∈ K, pair a.val z ∈ carrier number (stock A B U V) := by
  constructor
  · intro h
    obtain ⟨b,rfl⟩ := mem_range.mp h
    obtain ⟨p,k,e⟩ := legal_to A B U D hg u b.property
    rw [← e]
    exact data_in (p := p) k
  · rintro ⟨a,k,h⟩
    obtain ⟨p,e⟩ := mem_range.mp h
    obtain ⟨l,r⟩ := pair_inj.mp e
    have m : Carries P K p.val.a := carries_eq k l
    rw [← r]
    exact second_iff.mpr (legal_of B hg u (p := p.val) m)

theorem comparison_equiv (D : ModelsSeparation M) (hg : Generic P K) (u : Align P K F) (z : Z) :
    z ∈ comparisons (extension P K) F ↔
      ∃ a ∈ K, ∃ b c, z = pair b c ∧
        pair (pair a.val b) (pair a.val c) ∈ order number (stock A B U V) := by
  constructor
  · intro h
    obtain ⟨⟨⟨b,c⟩,hb,_,d⟩,rfl⟩ := mem_range.mp h
    obtain ⟨p,k,e⟩ := legal_to A B U D hg u hb
    change p.b = b at e
    subst b
    let q : R := ⟨p.a,c,fun x hx => p.ok _ (d.2.1 hx)⟩
    have ext : p.Ext q := ⟨First.ext_id _,d.change (u.agree (p := q) k)⟩
    obtain ⟨m,l⟩ := k
    have hp : p ∈ (stock A B U V).pool := m
    have hq : q ∈ (stock A B U V).pool := m
    exact ⟨_,l,sndCode p.b,sndCode c,rfl,(order_iff number hp hq).mpr ext⟩
  · rintro ⟨a,k,b,c,rfl,h⟩
    obtain ⟨⟨⟨p,q⟩,d⟩,e⟩ := mem_range.mp h
    obtain ⟨l,r⟩ := pair_inj.mp e
    obtain ⟨l₁,l₂⟩ := pair_inj.mp l
    obtain ⟨r₁,r₂⟩ := pair_inj.mp r
    have m : Carries P K p.val.a := carries_eq k l₁
    have n : Carries P K q.val.a := carries_eq k r₁
    rw [← l₂,← r₂]
    exact (compare_iff (legal_of B hg u (p := p.val) m) (legal_of B hg u (p := q.val) n)).mpr
      (d.2.change (fun x hx => (u.agree (p := q.val) n x hx).symm))

end IU13B.Factor
