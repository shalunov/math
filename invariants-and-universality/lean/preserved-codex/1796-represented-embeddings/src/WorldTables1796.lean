import Diagonal1796

/-! Readback of a ground-indexed table by genuine quotient membership.
Tuple alphabets may include labels, arithmetic indices and graph values. -/
noncomputable section
namespace IU1796
open Filter EastonBV EastonBV.Name IU1632 IU1794.Extension
universe u
variable {A B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}

def slot (B : Type u) [CompleteBooleanAlgebra B] (i : A) : Name B := check (Raw.label i)
def collect (f : A → B) : Name B := .sup A (slot B) f

lemma collect_at (f : A → B) (i : A) : mem (slot B i) (collect f) = f i :=
  ground_indicator_read Raw.label Raw.label_inj f i

def IsTable (G : Generic M B) (p : Trace M A → Prop) : Prop :=
  ∃ w : World G, ∀ z : World G, Belongs z w ↔
    ∃ i : Trace M A, p i ∧ ∃ hi : Own M (slot B i.val), z = value G (slot B i.val) hi

def Coefficients (G : Generic M B) (p : Trace M A → Prop) : Prop :=
  ∃ f : A → B, Has M f ∧ ∀ i : Trace M A, G.holds (f i.val) ↔ p i

lemma slot_inj {i j : A} (e : Same G (slot B i) (slot B j)) : i = j := by
  classical
  by_contra h
  unfold Same slot at e
  rw [check_beq,ite_eq_right (fun k => h (Raw.label_inj _ _ k))] at e
  exact G.bot e

theorem tables (A : Type u) : ∀ᶠ M in club, ∀ G : Generic M B,
    ∀ p : Trace M A → Prop, Coefficients G p ↔ IsTable G p := by
  have t (f : A → B) (x : Name B) := Truth.someS fun i =>
    (Truth.atom (f i)).and (Truth.atom (beq x (slot B i)))
  unfold Truth at t
  filter_upwards [diagonalS (fun i : A => own (slot B i)),
    diagonalS (fun f : A → B => (own (collect f)).and (diagonal (t f))),
    diagonal (fun x : Name B => has (fun i : A => mem (slot B i) x))]
    with M k h r G p
  constructor
  · rintro ⟨f,hf,e⟩
    refine ⟨value G _ (h f hf).1,fun z => Quotient.inductionOn z ?_⟩
    rintro ⟨x,hx⟩
    apply ((h f hf).2 x hx G).trans
    constructor
    · rintro ⟨i,hi,a,b⟩
      exact ⟨⟨i,hi⟩,(e ⟨i,hi⟩).mp a,k i hi,value_eq.mpr b⟩
    · rintro ⟨i,hi,_,he⟩
      exact ⟨_,i.property,(e _).mpr hi,value_eq.mp he⟩
  · rintro ⟨w,hw⟩
    induction w using Quotient.inductionOn with
    | _ x =>
      refine ⟨_,r x.val x.property,fun i => (hw (value G _ (k _ i.property))).trans ?_⟩
      constructor
      · rintro ⟨j,hj,_,e⟩
        exact (show i = j from Subtype.ext (slot_inj (value_eq.mp e))).symm ▸ hj
      · exact fun hi => ⟨i,hi,k _ i.property,rfl⟩

theorem product_slots (A D : Type u) : ∀ᶠ M in club, ∀ a : A, ∀ d : D,
    Has M (a,d) ↔ Has M a ∧ Has M d := by
  filter_upwards [diagonalS (fun i : A × D => (has i.1).and (has i.2)),
    diagonalS fun a : A => diagonalS fun d : D => has (a,d)] with M h e a d
  exact ⟨h (a,d),fun g => e _ g.1 _ g.2⟩

abbrev NatU := ULift.{u} ℕ

def NamedStream (G : Generic M B) (s : ℕ → Trace M A) : Prop :=
  IsTable G (fun z : Trace M (NatU.{u} × A) => (s z.val.1.down).val = z.val.2)

theorem stream_iff (A : Type u) : ∀ᶠ M in club, ∀ G : Generic M B, ∀ s : ℕ → Trace M A,
    Listed G s ↔ NamedStream G s := by
  filter_upwards [tables (B := B) (NatU.{u} × A),product_slots NatU.{u} A,
    countably (fun n : ℕ => has (ULift.up.{u} n)),
    diagonalS (fun f : Stream A B => has (fun i : NatU.{u} × A => f i.1.down i.2)),
    diagonalS (fun f : NatU.{u} × A → B => has (fun (n : ℕ) a => f (ULift.up n,a)))]
    with M code prod nums fw bw G s
  unfold NamedStream
  rw [← code]
  constructor
  · rintro ⟨f,hf,e⟩
    refine ⟨_,fw f hf,fun i => ?_⟩
    exact (e _ ⟨i.val.2,((prod _ _).mp i.property).2⟩).trans Subtype.val_inj.symm
  · rintro ⟨f,hf,e⟩
    refine ⟨_,bw f hf,fun n i => ?_⟩
    exact (e ⟨(ULift.up n,i.val),(prod _ _).mpr ⟨nums n,i.property⟩⟩).trans Subtype.val_inj

end IU1796
