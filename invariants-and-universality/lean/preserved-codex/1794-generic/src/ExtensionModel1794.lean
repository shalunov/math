import MissingFacesGeneric1794

/-! The external model. Quotient all the names in the fragment by
generic equality. Its membership is well founded and extensional.
Power names give the full internal subsets, including new ones. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension
open Filter Cardinal EastonBV EastonBV.Name IU1631
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ q : Cardinal.{u}} {G : Generic M B}

theorem Same.symm {x y : Name B} (h : Same G x y) : Same G y x :=
  G.mono (beq_symm _ _).le h

theorem Same.trans {x y z : Name B} (h : Same G x y) (k : Same G y z) : Same G x z :=
  G.mono (beq_trans _ _ _) (G.meet h k)

theorem In.move {x y a b : Name B} (h : In G x a) (he : Same G x y) (ha : Same G a b) :
    In G y b := by
  have h' := G.mono (mem_congr_item _ _ _) (G.meet he h)
  exact G.mono (mem_congr_set (x := a) (y := b) ((beq_iff a b).le.trans inf_le_left))
    (G.meet ha h')

theorem reflexive (G : Generic M B) (x : Name B) : Same G x x :=
  G.mono (beq_refl _).ge G.top

abbrev LocalName (M : Hull.{u}) (B : Type u) [CompleteBooleanAlgebra B] :=
  {x : Name B // Own M x}

def relation (G : Generic M B) : Setoid (LocalName M B) where
  r x y := Same G x.val y.val
  iseqv := ⟨fun x => reflexive G x.val,fun h => Same.symm h,fun h k => Same.trans h k⟩

abbrev World (G : Generic M B) := Quotient (relation G)
def value (G : Generic M B) (x : Name B) (h : Own M x) : World G := Quotient.mk _ ⟨x,h⟩
def Belongs (x y : World G) : Prop :=
  Quotient.liftOn₂ x y (fun a b => In G a.val b.val)
    (fun _ _ _ _ h k => propext ⟨fun e => In.move e h k,
      fun e => In.move e (Same.symm h) (Same.symm k)⟩)

theorem value_eq {x y : Name B} {hx : Own M x} {hy : Own M y} :
    value G x hx = value G y hy ↔ Same G x y :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem value_mem {x y : Name B} {hx : Own M x} {hy : Own M y} :
    Belongs (value G x hx) (value G y hy) ↔ In G x y := Iff.rfl

def Extensional (G : Generic M B) :=
  ∀ x y : World G, (∀ z : World G, Belongs z x ↔ Belongs z y) → x = y

theorem world_extensional :
    ∀ᶠ M in club, ∀ G : Generic M B, Extensional G := by
  have h : ∀ᶠ M in club, ∀ x : Name B, Own M x → ∀ y : Name B, Own M y →
      ∀ G : Generic M B, Same G x y ↔ SubsetIn G x y ∧ SubsetIn G y x :=
    diagonal fun x => diagonal fun y => extensional x y
  filter_upwards [h] with M hm G x y
  refine Quotient.inductionOn₂ x y ?_
  rintro ⟨a,ha⟩ ⟨b,hb⟩ e
  exact value_eq.mpr ((hm a ha b hb G).mpr
    ⟨fun z hz => (e (value G z hz)).mp,fun z hz => (e (value G z hz)).mpr⟩)

def Unfolds (G : Generic M B) :=
  ∀ x : Name B, Own M x → ∀ y : Name B, Own M y → In G y x →
    ∃ i : x.idx, Own M (x.item i) ∧ G.holds (x.weight i) ∧ Same G y (x.item i)

theorem unfolds : ∀ᶠ M in club, ∀ G : Generic M B, Unfolds G := by
  have h : ∀ᶠ M in club, ∀ x : Name B, Own M x → ∀ y : Name B, Own M y →
      ∀ G : Generic M B, In G y x →
      ∃ i : x.idx, Own M (x.item i) ∧ G.holds (x.weight i) ∧ Same G y (x.item i) := by
    apply diagonal
    intro x
    apply diagonal
    intro y
    have he := Truth.someS fun i : x.idx =>
      (Truth.atom (x.weight i)).and (Truth.atom (beq y (x.item i)))
    unfold Truth at he
    filter_upwards [he,diagonalS (fun i => own (x.item i))] with _ h' hi G hy
    obtain ⟨i,hi',hz⟩ := (h' G).mp hy
    exact ⟨i,hi i hi',hz⟩
  exact h.mono fun _ hm G x hx y hy => hm x hx y hy G

theorem wellFounded (h : Unfolds G) : WellFounded (@Belongs B _ M G) := by
  have acc (x : Name B) (hx : Own M x) : Acc Belongs (value G x hx) := by
    induction x with
    | sup I a w ih =>
      constructor
      intro y
      refine Quotient.inductionOn y ?_
      rintro ⟨b,hb⟩ hy
      obtain ⟨i,hi,_,e⟩ := h _ hx b hb hy
      change Acc Belongs (value G b hb)
      rw [show value G b hb = value G (a i) hi from value_eq.mpr e]
      exact ih i hi
  exact ⟨fun x => Quotient.inductionOn x fun a => acc a.val a.property⟩

def FullPower (G : Generic M B) (κ : Cardinal.{u}) : Prop :=
  ∃ (h : Own M (Power.name B κ)) (k : Own M (ord B κ)),
  ∀ x : World G, Belongs x (value G (Power.name B κ) h) ↔
    ∀ z : World G, Belongs z x → Belongs z (value G (ord B κ) k)

theorem full_power (κ : Cardinal.{u}) : ∀ᶠ M in club, ∀ G : Generic M B, FullPower G κ := by
  have h : ∀ᶠ M in club, ∀ x : Name B, Own M x → ∀ G : Generic M B,
      In G x (Power.name B κ) ↔ SubsetIn G x (ord B κ) :=
    diagonal fun x => truth_power x κ
  filter_upwards [h,own (Power.name B κ),own (ord B κ)] with M hm hp ho G
  refine ⟨hp,ho,fun x => Quotient.inductionOn x ?_⟩
  rintro ⟨a,ha⟩
  refine (hm a ha G).trans ⟨fun hsub z => Quotient.inductionOn z ?_,fun he b hb =>
    he (value G b hb)⟩
  exact fun b => hsub b.val b.property

abbrev Trace (M : Hull.{u}) (A : Type u) := {x : A // Has M x}
/-- The graph interpreted from the single internal enumeration is genuinely
bijective onto the elements of the power object in the quotient. -/
def RealizedSize (G : Generic M B) (R : Name B) (q : Cardinal.{u}) : Prop :=
  ∃ (h : Own M R) (f : Color q → Name B) (_ : Own M f)
    (e : Trace M (Color q) ≃ {x : World G // Belongs x (value G R h)}),
    ∀ i, ∃ hi : Own M (f i.val), (e i).val = value G (f i.val) hi

theorem realize_size (R : Name B) (q : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M B, Size G R q → RealizedSize G R q := by
  have h : ∀ᶠ M in club, ∀ f : Color q → Name B, Own M f → ∀ i, Has M i → Own M (f i) :=
    diagonal fun f => diagonalS fun i => own (f i)
  filter_upwards [own R,h] with M hr hm G hs
  obtain ⟨f,hf,ht,hi,hc⟩ := hs
  let g (i : Trace M (Color q)) : {x : World G // Belongs x (value G R hr)} :=
    ⟨value G (f i.val) (hm f hf _ i.property),ht _ i.property⟩
  have hin : Function.Injective g := fun i j e =>
    Subtype.ext (hi _ i.property _ j.property (value_eq.mp (congrArg Subtype.val e)))
  have sur : Function.Surjective g := by
    rintro ⟨x,hx⟩
    induction x using Quotient.inductionOn with
    | _ a =>
      obtain ⟨j,hj,he⟩ := hc a.val a.property hx
      exact ⟨⟨j,hj⟩,Subtype.ext (value_eq.mpr (Same.symm he))⟩
  exact ⟨hr,f,hf,Equiv.ofBijective g ⟨hin,sur⟩,fun i => ⟨hm f hf _ i.property,rfl⟩⟩

end IU1794.Extension
end
