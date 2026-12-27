import IU4101ProductRows

open IU16410 IU823FO IU4101ADRecoding Classical
noncomputable section
namespace IU4101ModelInlet
universe u
variable {V : Type u} [Membership V V]
set_option maxHeartbeats 7000000
set_option maxRecDepth 7000

/-- Exact original recursion/formula syntax under any supplied
    membership structure. This is not elementarity or absoluteness. -/
theorem reify_literal (φ : IU16410.Formula) (s : Nat → V) :
    IU4102.sat (IU4101ProductRows.reify φ) s ↔ φ.holds (fun x y : V => x ∈ y) s := by
  induction φ generalizing s with
  | eq => rfl
  | mem => rfl
  | bot => rfl
  | imp p q hp hq => exact imp_congr (hp _) (hq _)
  | all p hp => exact forall_congr' (fun x => hp (IU16410.push x s))

/-- Put the exact existing membership and internal omega of the
    original ZF structure into the public IU823FO API. The choices
    below are uniquely specified set operations, not a choice axiom
    inside the membership universe. Unused presentation fields of
    IU16410.Sets are parked at the actual empty set. -/
noncomputable def ofZF (H : IU4102.ZF V) {w : V} (hw : IU4102.omega w) : IU823FO.Model.{u} := by
  let z := hw.1.1.choose
  have hzw : z ∈ w := hw.1.1.choose_spec.1
  have hz : IU4102.void z := hw.1.1.choose_spec.2
  let P (x y : V) := (H.2.2.2.1 x y).choose
  have HP (x y : V) : IU4102.two (P x y) x y := (H.2.2.2.1 x y).choose_spec
  let U (x : V) := (H.2.2.2.2.1 x).choose
  have HU (x t : V) : t ∈ U x ↔ ∃ y, y ∈ x ∧ t ∈ y := (H.2.2.2.2.1 x).choose_spec t
  let Pow (x : V) := (H.2.2.2.2.2.1 x).choose
  have Hpow (x t : V) : t ∈ Pow x ↔ IU4102.sub t x := (H.2.2.2.2.2.1 x).choose_spec t
  let sk : Sets.{u} := {
    obj := V
    mem := fun x y => x ∈ y
    empty := z
    pair := P
    sUnion := U
    power := Pow
    app := fun _ _ => z
    omega := w
    omegaOne := z
    omegaTwo := z
    K := z
  }
  have succP (x : V) : IU4102.succ x (U (P x (P x x))) := by
    intro t
    rw [HU]
    constructor
    · rintro ⟨y,m,h⟩
      rcases (HP _ _ _).mp m with rfl|rfl
      · exact .inl h
      · exact .inr (((HP _ _ _).mp h).elim id id)
    · rintro (h|rfl)
      · exact ⟨x,(HP _ _ _).mpr (.inl rfl),h⟩
      · exact ⟨P t t,(HP _ _ _).mpr (.inr rfl),(HP _ _ _).mpr (.inl rfl)⟩
  have ind (A : V) : sk.inductiveSet A ↔ IU4102.induct A := by
    change z ∈ A ∧ (∀ x, x ∈ A → U (P x (P x x)) ∈ A) ↔ IU4102.induct A
    constructor
    · rintro ⟨a,h⟩
      exact ⟨⟨z,a,hz⟩,fun x hx => ⟨_,h x hx,succP x⟩⟩
    · rintro ⟨⟨e,hE,ez⟩,s⟩
      refine ⟨(IU4103.emptyEq H ez hz) ▸ hE,fun x hx => ?_⟩
      obtain ⟨y,hy,k⟩ := s x hx
      exact (IU4103.succEq H k (succP x)) ▸ hy
  refine {
    toSets := sk
    ext := H.1
    empty_spec := hz
    pair_spec := HP
    union_spec := HU
    power_spec := Hpow
    infinity := ⟨(ind w).mpr hw.1,fun A ha => hw.2 A ((ind A).mp ha)⟩
    foundation := ?_
    separation := ?_
    replacement := ?_
  }
  · intro x hx
    exact H.2.1 x (fun h => hx (IU4103.emptyEq H h hz))
  · intro p s A
    obtain ⟨b,e⟩ := H.2.2.2.2.2.2.1 (IU4101ProductRows.reify p) s A
    exact ⟨b,fun x => (e x).trans (and_congr_right (fun _ => reify_literal p _) )⟩
  · intro p s A unique
    have u (x : V) (h : x ∈ A) :
        ∃ y, ∀ z, IU4102.sat (IU4101ProductRows.reify p) (IU4102.push z (IU4102.push x s)) ↔ z = y := by
      obtain ⟨y,hy,only⟩ := unique x h
      exact ⟨y,fun z => (reify_literal p _).trans ⟨only z,fun e => e.symm ▸ hy⟩⟩
    obtain ⟨b,e⟩ := H.2.2.2.2.2.2.2 (IU4101ProductRows.reify p) s A u
    exact ⟨b,fun y => (e y).trans (exists_congr fun x => and_congr_right (fun _ => reify_literal p _))⟩

theorem model_objects (H : IU4102.ZF V) {w : V} (hw : IU4102.omega w) :
    (ofZF H hw).obj = V := rfl

theorem model_membership (H : IU4102.ZF V) {w : V} (hw : IU4102.omega w) (x y : V) :
    (ofZF H hw).mem x y ↔ x ∈ y := Iff.rfl

theorem model_omega (H : IU4102.ZF V) {w : V} (hw : IU4102.omega w) :
    (ofZF H hw).omega = w := rfl

/-- Existing literal AD yields genuine internal paired AD on that
    same structure, rather than on a separately postulated model. -/
theorem actual_ofZF_AD (H : IU4102.ZF V) {w : V} (hw : IU4102.omega w) (ad : IU4102.AD w) :
    IU823FO.AD (ofZF H hw) :=
  IU4101ADBridge.paired_AD_of_literal (ofZF H hw) ad

end IU4101ModelInlet
