import IUFaceDomain1794

/-! Direct evaluation of the original W-type under a filter on the
original conditions. Both the old sets and the valuation are defined
before any quotient, Boolean projection, or choice of cardinals. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I P : Type u} [CompleteBooleanAlgebra B] [Preorder P] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}


def old (M : Hull.{u}) : PSet.{u} → SetObj.{u}
  | .mk I f => .mk (ULift.{u+1} {i : I // Has M i}) fun i => old M (f i.down.val)

def base (M : Hull.{u}) : SetObj.{u} :=
  .mk {a : PSet.{u} // Own M a} fun a => old M a.val

theorem old_mem (a : PSet.{u}) (z : SetObj.{u}) :
    z ∈ old M a ↔ ∃ i : a.Type, Has M i ∧ z.Equiv (old M (a.Func i)) := by
  cases a with
  | mk I f =>
    rw [old,PSet.mem_def]
    exact ⟨fun ⟨i,h⟩ => ⟨_,i.down.property,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨⟨i,hi⟩⟩,h⟩⟩

theorem base_mem (z : SetObj.{u}) :
    z ∈ base M ↔ ∃ a : PSet.{u}, Own M a ∧ z.Equiv (old M a) := by
  rw [base,PSet.mem_def]
  exact ⟨fun ⟨a,h⟩ => ⟨_,a.property,h⟩,fun ⟨a,ha,h⟩ => ⟨⟨a,ha⟩,h⟩⟩

variable (e : Presentation P B) (H : FilterOn M P)
def eval : Name B → SetObj.{u}
  | .sup I f w => .mk (ULift.{u+1} {i : I // Has M i ∧ ∃ p ∈ H.carrier, e.image p ≤ w i})
      fun i => eval (f i.down.val)

theorem eval_mem (a : Name B) (z : SetObj.{u}) :
    z ∈ eval e H a ↔ ∃ i : a.idx, Has M i ∧ (∃ p ∈ H.carrier, e.image p ≤ a.weight i) ∧
      z.Equiv (eval e H (a.item i)) := by
  cases a with
  | sup I f w =>
    rw [eval,PSet.mem_def]
    exact ⟨fun ⟨i,h⟩ => ⟨_,i.down.property.1,i.down.property.2,h⟩,
      fun ⟨i,hi,hp,h⟩ => ⟨⟨⟨i,hi,hp⟩⟩,h⟩⟩

theorem eval_check (a : PSet.{u}) : eval e H (check a) = old M a := by
  induction a with
  | mk I f ih =>
    rw [check,eval,old]
    have h (i : I) : (Has M i ∧ ∃ p ∈ H.carrier, e.image p ≤ ⊤) = Has M i := by
      obtain ⟨p,hp⟩ := H.nonempty
      exact propext ⟨And.left,fun hi => ⟨hi,p,hp,le_top⟩⟩
    simp only [ih]
    exact congrArg (fun Q : I → Prop => PSet.mk (ULift.{u+1} {i : I // Q i})
      fun i => old M (f i.down.val)) (funext h)

structure Closed (M : Hull.{u}) (B : Type u) [CompleteBooleanAlgebra B] : Prop where
  child : ∀ a : PSet.{u}, Own M a → ∀ i : a.Type, Has M i → Own M (a.Func i)
  checkOwn : ∀ a : PSet.{u}, Own M a → Own M (check a : Name B)
  pairs : ∀ a : PSet.{u}, Own M a → ∀ b : PSet.{u}, Own M b → Own M (groundPair a b)
  item : ∀ a : Name B, Own M a → ∀ i : a.idx, Has M i → Own M (a.item i)
  entry : ∀ a : Name B, Own M a → ∀ b : Name B, Own M b → ∀ G : Generic M B, In G b a →
    ∃ i : a.idx, Has M i ∧ G.holds (a.weight i) ∧ Same G b (a.item i)

theorem closed : ∀ᶠ M in club, Closed M B := by
  have h := diagonal fun a : Name B => diagonal fun b : Name B =>
    Truth.someS fun i : a.idx => (Truth.atom (a.weight i)).and (Truth.atom (beq b (a.item i)))
  filter_upwards [diagonal fun a : PSet.{u} => diagonalS fun i => own (a.Func i),
    diagonal fun a : PSet.{u} => own (check a : Name B),
    diagonal fun a : PSet.{u} => diagonal fun b => own (groundPair a b),
    diagonal fun a : Name B => diagonalS fun i => own (a.item i),h] with M hi hc hp hn hh
  exact ⟨hi,hc,hp,hn,fun a ha b hb g => (hh a ha b hb g).mp⟩

theorem Closed.down (h : Closed M B) {x y : SetObj.{u}} (hx : x ∈ base M) (hy : y ∈ x) :
    y ∈ base M := by
  obtain ⟨a,ha,ea⟩ := (base_mem _).mp hx
  obtain ⟨i,hi,ei⟩ := (old_mem _ _).mp ((PSet.Mem.congr_right ea).mp hy)
  exact (base_mem _).mpr ⟨_,h.child _ ha _ hi,ei⟩

structure Chart (e : Presentation P B) (H : FilterOn M P) (m : Interpretation G κ θ) : Prop where
  cl : Closed M B
  proj : Projects e H G

namespace Chart
variable {e H} {m : Interpretation G κ θ} (c : Chart e H m)
include c

theorem evaluated {a : Name B} (ha : Own M a) :
    (eval e H a).Equiv (collapse m.model.founded (value G _ ha)) := by
  induction a with
  | sup I f w ih =>
    apply PSet.Mem.ext
    intro z
    rw [eval_mem,collapse_mem]
    constructor
    · rintro ⟨i,hi,hp,ez⟩
      have ho := c.cl.item _ ha _ hi
      exact ⟨value G _ ho,G.mono (entry_mem _ i) ((c.proj _).mpr hp),ez.trans (ih i ho)⟩
    · rintro ⟨x,hx,ez⟩
      induction x using Quotient.inductionOn with
      | _ b =>
        obtain ⟨i,hi,hw,he⟩ := c.cl.entry _ ha _ b.property G hx
        have ho := c.cl.item _ ha _ hi
        have eq := (collapse_eq m.model.founded m.model.ext (value G _ b.property)
          (value G _ ho)).mpr (value_eq.mpr he)
        exact ⟨i,hi,(c.proj _).mp hw,(ez.trans eq).trans (ih i ho).symm⟩

theorem names {a : Name B} (ha : Own M a) : Full.Ref m a (eval e H a) := ⟨ha,c.evaluated ha⟩

theorem checkRef {a : PSet.{u}} (ha : Own M a) : Full.Ref m (check a) (old M a) := by
  rw [← eval_check e H]
  exact c.names (c.cl.checkOwn _ ha)

theorem eq {a b : Name B} (ha : Own M a) (hb : Own M b) :
    (eval e H a).Equiv (eval e H b) ↔ ∃ p ∈ H.carrier, e.image p ≤ beq a b := by
  rw [← c.proj]
  have u := c.evaluated ha
  have v := c.evaluated hb
  exact (show (eval e H a).Equiv (eval e H b) ↔ _ from
    ⟨fun h => u.symm.trans (h.trans v),fun h => u.trans (h.trans v.symm)⟩).trans
    ((collapse_eq _ m.model.ext _ _).trans value_eq)

theorem mem {a b : Name B} (ha : Own M a) (hb : Own M b) :
    eval e H a ∈ eval e H b ↔ ∃ p ∈ H.carrier, e.image p ≤ Name.mem a b :=
  (Full.member m (c.names ha) (c.names hb)).symm.trans (c.proj _)

theorem pair {a b : Name B} (ha : Own M a) (hb : Own M b) :
    (eval e H (Name.pair a b)).Equiv (pairSet (eval e H a) (eval e H b)) :=
  (c.evaluated (m.laws.pairs _ ha _ hb)).trans
    ((collapse_pair m.model.founded m.kur (value G _ ha) (value G _ hb)).trans
      (pairSet_congr (c.evaluated ha).symm (c.evaluated hb).symm))

theorem oldPair {a b : PSet.{u}} (ha : Own M a) (hb : Own M b) :
    (old M (groundPair a b)).Equiv (pairSet (old M a) (old M b)) := by
  rw [← eval_check e H,check_groundPair,← eval_check e H a,← eval_check e H b]
  exact c.pair (c.cl.checkOwn _ ha) (c.cl.checkOwn _ hb)

theorem oldMem {a b : PSet.{u}} (ha : Own M a) (hb : Own M b) :
    old M a ∈ old M b ↔ a ∈ b := by
  rw [← Full.member m (c.checkRef ha) (c.checkRef hb)]
  unfold In
  rw [check_mem_exact]
  by_cases h : a ∈ b
  · rw [ite_eq_left h]
    exact iff_of_true G.top h
  · rw [ite_eq_right h]
    exact iff_of_false G.bot h

theorem oldEq {a b : PSet.{u}} (ha : Own M a) (hb : Own M b) :
    (old M a).Equiv (old M b) ↔ a.Equiv b := by
  rw [← eval_check e H a,← eval_check e H b,c.eq (c.cl.checkOwn _ ha) (c.cl.checkOwn _ hb),
    ← c.proj,check_beq]
  by_cases h : a.Equiv b
  · rw [ite_eq_left h]
    exact iff_of_true G.top h
  · rw [ite_eq_right h]
    exact iff_of_false G.bot h

end Chart
end IU1794.Extension.Internal.Ordinary
end
