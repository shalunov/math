import CohenQuotientUnion16410

/-! Definability of the actual Cohen quotient forcing relation in the
ground membership language. The encoded equality is existence of one
ground certificate. Its agreement with the existing finite derivations
was checked using transitive rooms; no forcing axiom is supplied. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000

namespace IU16410.CohenRealization.BinaryNames
open IU11121.Forcing ZFCModel
variable {V : ZFCModel.{0}} {P : V.obj}

def CodeMatch (V : ZFCModel.{0}) (P p a b : V.obj) : Prop :=
  ∃ T, Certified V P T ∧ Row V T p a b

def CodeMember (V : ZFCModel.{0}) (P p a b : V.obj) : Prop :=
  ∃ y, Reads V P p y b ∧ CodeMatch V P p a y

theorem dCodeMatch (V : ZFCModel.{0}) (P p a b : Nat) :
    V.D (fun s => CodeMatch V (s P) (s p) (s a) (s b)) := by
  unfold CodeMatch
  apply D.some
  exact (dCertified V (P+1) 0).both (dRow V 0 (p+1) (a+1) (b+1))

theorem dCodeMember (V : ZFCModel.{0}) (P p a b : Nat) :
    V.D (fun s => CodeMember V (s P) (s p) (s a) (s b)) := by
  unfold CodeMember
  apply D.some
  exact (dReads V (P+1) (p+1) 0 (b+1)).both (dCodeMatch V (P+1) (p+1) (a+1) 0)

theorem codeMatch_iff (cover : TransitiveCover V) (hP : ∀ q, V.mem q P ↔ V.AddCondition q)
    {p a b : V.obj} (hp : V.AddCondition p) :
    CodeMatch V P p a b ↔ Matches (addOrder V) p a b := by
  constructor
  · rintro ⟨T,cert,row⟩
    exact .coded (self hp) ((certified_iff hP T).mp cert) ⟨hp,row⟩
  · intro e
    obtain ⟨D,hD,abD⟩ := cover (V.pair a b)
    have aD := hD _ abD a ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
    have bD := hD _ abD b ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
    obtain ⟨R,eq⟩ := room_exists V D hD
    obtain ⟨S,M⟩ := greatest_certificate V R.conditions R.space
    have pos : R.conditions = P := V.laws.ext _ _ fun q => (R.poset q).trans (hP q).symm
    have row := matches_to_room cover e hp R M (eq.symm ▸ aD) (eq.symm ▸ bD)
    exact ⟨S,pos ▸ M.certified,row⟩

theorem codeMember_iff (cover : TransitiveCover V) (hP : ∀ q, V.mem q P ↔ V.AddCondition q)
    {p a b : V.obj} (hp : V.AddCondition p) :
    CodeMember V P p a b ↔ InName (addOrder V) p a b :=
  exists_congr fun w => and_congr (reads_iff hP p w b) (codeMatch_iff cover hP hp)

def CodeForces (V : ZFCModel.{0}) (P : V.obj) (s : Nat → V.obj) : Formula → V.obj → Prop
  | .eq i j,p => CodeMatch V P p (s i) (s j)
  | .mem i j,p => CodeMember V P p (s i) (s j)
  | .bot,_ => False
  | .imp a b,p => ∀ q, Below V P q p → CodeForces V P s a q →
      ∃ r, Below V P r q ∧ CodeForces V P s b r
  | .all a,p => ∀ x q, Below V P q p →
      ∃ r, Below V P r q ∧ CodeForces V P (push x s) a r

/-- A real first-order code is produced uniformly by recursion on the
very same input syntax, with arbitrary parameter positions. -/
theorem dCodeForces (V : ZFCModel.{0}) (φ : Formula) (P p : Nat) (ι : Nat → Nat) :
    V.D (fun e => CodeForces V (e P) (fun i => e (ι i)) φ (e p)) := by
  induction φ generalizing P p ι with
  | eq i j => exact dCodeMatch V P p (ι i) (ι j)
  | mem i j => exact dCodeMember V P p (ι i) (ι j)
  | bot => exact ⟨.bot,fun _ => Iff.rfl⟩
  | imp a b ih jh =>
    change V.D (fun e => ∀ q, Below V (e P) q (e p) → CodeForces V (e P)
      (fun i => e (ι i)) a q → ∃ r, Below V (e P) r q ∧ CodeForces V (e P) (fun i => e (ι i)) b r)
    apply D.every
    apply D.imp (dBelow V (P+1) 0 (p+1))
    apply D.imp (ih (P+1) 0 (fun i => ι i+1))
    apply D.some
    exact (dBelow V (P+2) 0 1).both (jh (P+2) 0 (fun i => ι i+2))
  | all a ih =>
    change V.D (fun e => ∀ x q, Below V (e P) q (e p) →
      ∃ r, Below V (e P) r q ∧ CodeForces V (e P) (push x fun i => e (ι i)) a r)
    apply D.every
    apply D.every
    apply D.imp (dBelow V (P+2) 0 (p+2))
    apply D.some
    have ih' := ih (P+3) 0 (fun | 0 => 2 | i+1 => ι i+3)
    exact (dBelow V (P+3) 0 1).both (ih'.congr (fun e => by
      have eq : (fun i => e ((fun | 0 => 2 | i+1 => ι i+3) i)) =
          push (e 2) (fun i => e (ι i+3)) := by
        funext i
        cases i <;> rfl
      rw [eq]))

theorem codeForces_iff (cover : TransitiveCover V)
    (hP : ∀ q, V.mem q P ↔ V.AddCondition q) (φ : Formula) (s : Nat → V.obj) {p : V.obj}
    (hp : V.AddCondition p) :
    CodeForces V P s φ p ↔ Forces (addOrder V) s φ p := by
  induction φ generalizing s p with
  | eq => exact codeMatch_iff cover hP hp
  | mem => exact codeMember_iff cover hP hp
  | bot => exact Iff.rfl
  | imp a b ih jh =>
    constructor
    · intro h q l yes
      obtain ⟨r,rl,sat⟩ := h q ((below_iff hP _ _).mpr l) ((ih _ l.1).mpr yes)
      exact ⟨r,(below_iff hP _ _).mp rl,(jh _ ((hP _).mp rl.1)).mp sat⟩
    · intro h q l yes
      obtain ⟨r,rl,sat⟩ := h q ((below_iff hP _ _).mp l) ((ih _ ((hP _).mp l.1)).mp yes)
      exact ⟨r,(below_iff hP _ _).mpr rl,(jh _ rl.1).mpr sat⟩
  | all a ih =>
    constructor
    · intro h x q l
      obtain ⟨r,rl,sat⟩ := h x q ((below_iff hP _ _).mpr l)
      exact ⟨r,(below_iff hP _ _).mp rl,(ih _ ((hP _).mp rl.1)).mp sat⟩
    · intro h x q l
      obtain ⟨r,rl,sat⟩ := h x q ((below_iff hP _ _).mp l)
      exact ⟨r,(below_iff hP _ _).mpr rl,(ih _ rl.1).mpr sat⟩

/-- Quotient satisfaction has the actual internally definable forcing
readout on this supplied filter, not an externally assigned truth field. -/
theorem truth_by_code (cover : TransitiveCover V) (hP : ∀ q, V.mem q P ↔ V.AddCondition q)
    {F : GenericFilter V} (g : GenericOnAdd F) (φ : Formula) (s : Nat → V.obj) :
    φ.holds g.mem (g.name ∘ s) ↔ ∃ p, F.holds p ∧ CodeForces V P s φ p :=
  (g.truth s φ).trans (exists_congr fun p =>
    and_congr_right fun hp => (codeForces_iff cover hP φ s (p := p) (F.condition p hp)).symm)

end IU16410.CohenRealization.BinaryNames

#print axioms IU16410.CohenRealization.BinaryNames.dCodeForces
#print axioms IU16410.CohenRealization.BinaryNames.codeForces_iff
#print axioms IU16410.CohenRealization.BinaryNames.truth_by_code
