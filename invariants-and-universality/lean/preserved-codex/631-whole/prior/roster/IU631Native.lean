import IU823Real
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

/-- No standardness hypothesis on the model's natural numbers. -/
def Tail (x y : Real M) : Prop :=
  ∃ l : N M, ∀ t : N M, l ≤ t → bit x t = bit y t

theorem eqTail (x : Real M) : Tail x x := ⟨0,fun _ _ => rfl⟩
theorem revTail {x y : Real M} (h : Tail x y) : Tail y x := by
  obtain ⟨l,h⟩ := h
  exact ⟨l,fun t e => (h t e).symm⟩

theorem thenTail {x y z : Real M} (h : Tail x y) (g : Tail y z) : Tail x z := by
  obtain ⟨l,h⟩ := h
  obtain ⟨m,g⟩ := g
  exact ⟨cp l m,fun t e => (h _ (ll (cpL _ _) e)).trans (g _ (ll (cpR _ _) e))⟩

theorem tailD (hx : RV A x) (hy : RV A y) :
    D A (fun a => Tail (x a) (y a)) := by
  have v := hx.bit.up.up
  have w := hy.bit.up.up
  unfold Tail
  apply D.exN
  apply D.allN
  apply D.imp
  · fr
  · exact (v.call (Num.norm (V.last _))).eq (w.call (Num.norm (V.last _)))

def ClassOf (x : Real M) (q : M.obj) :=
  ∀ v, M.mem v q ↔ ∃ y : Real M, v = y.v ∧ Tail x y

def cls (x : Real M) : M.obj := pick M.empty (ClassOf x)

theorem clsSpec (x : Real M) : ClassOf x (cls x) := by
  obtain ⟨q,h⟩ := sep (M.power M.omega)
    (p:=fun v => ∃ y : Real M, v = y.v ∧ Tail x y) (by
      apply D.exR
      apply D.and
      · fr
      · exact tailD (RV.const x) (RV.view (V.last _)))
  have t : ClassOf x q := by
    intro v
    rw [h]
    exact ⟨And.right,by rintro u; refine ⟨?_,u⟩; obtain ⟨r,rfl,_⟩ := u
                        exact (M.power_spec _ _).mpr r.sub⟩
  have j : ∀ z, ClassOf x z → z = q := fun z e => M.ext _ _ (fun v => (e v).trans (t v).symm)
  rwa [cls,pick_spec t j]

theorem clsV (hx : RV A x) : V A (fun a => cls (x a)) := by
  apply V.pick (r:=fun a q => ClassOf (x a) q) (V.const _)
  unfold ClassOf
  apply D.all
  apply D.iff
  · fr
  · apply D.exR
    apply D.and
    · fr
    · exact tailD hx.up.up.up (RV.view (V.last _))

theorem clsEq (x y : Real M) : cls x = cls y ↔ Tail x y := by
  constructor
  · intro h
    have u := (clsSpec y y.v).mpr ⟨y,rfl,eqTail y⟩
    rw [← h] at u
    obtain ⟨z,e,hz⟩ := (clsSpec x _).mp u
    rwa [Real.ext e]
  · intro t
    apply M.ext
    intro v
    rw [clsSpec x,clsSpec y]
    exact exists_congr fun z => and_congr_right fun _ =>
      ⟨thenTail (revTail t),thenTail t⟩

theorem quotientSet (M : Model.{u}) :
    ∃ Q, ∀ q, M.mem q Q ↔ ∃ x : Real M, q = cls x := by
  obtain ⟨Q,h⟩ := replace (M.power M.omega) (clsV (RV.view (V.root M)))
  refine ⟨Q,fun q => (h q).trans ?_⟩
  constructor
  · rintro ⟨x,_,e⟩
    exact ⟨view M x,e⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.v,(M.power_spec _ _).mpr x.sub,by rw [view_eq]⟩

theorem binaryGraph (x : Real M) :
    ∃ g, Graph (bit x) g ∧ (∀ i, val M g i = 0 ∨ val M g i = 1) ∧
      ∀ i : N M, M.mem i.v x.v ↔ val M g i = 1 := by
  obtain ⟨g,e⟩ := bitIn x
  refine ⟨g,e,?_,?_⟩
  · intro i
    rw [e.val_eq]
    unfold bit
    split <;> simp
  · intro i
    rw [e.val_eq]
    unfold bit
    split <;> simp_all [Ne.symm nz]

theorem fromGraph {f : Fn M} {g : M.obj} (hg : Graph f g) (hb : ∀ i, f i = 0 ∨ f i = 1) :
    ∃ x : Real M, bit x = f := by
  refine ⟨tape f,funext fun i => ?_⟩
  rw [(show Inside f from ⟨g,hg⟩).bit_tape]
  rcases hb i with e|e <;> simp [e]

def col (x : Real M) (j : N M) : Real M :=
  tape (fun t => bit x (cp j t))

theorem colFn (hx : RV A x) (hj : Num A j) :
    FnV A (fun a t => bit (x a) (cp (j a) t)) :=
  hx.bit.up.call (hj.up.cp (Num.norm (V.last _)))

theorem colV (hx : RV A x) (hj : Num A j) :
    RV A (fun a => col (x a) (j a)) := (colFn hx hj).tape

theorem atCol (x : Real M) (j t : N M) : bit (col x j) t = bit x (cp j t) :=
  (((colFn (A:=base M) (RV.const x) (Num.const j)).internal M.empty).bit_tape t).trans
    (bit_bool _ _)

syntax "roster1" : tactic
macro_rules
 | `(tactic| roster1) => `(tactic| first
   | with_reducible apply clsV | with_reducible apply colV
   | with_reducible apply tailD | fo5)
macro "roster" : tactic => `(tactic| repeat' roster1)
end IU631FO
