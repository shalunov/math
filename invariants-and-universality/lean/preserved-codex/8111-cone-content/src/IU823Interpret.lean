import IU823Runs
import IU823Codes
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}

/-- Every definable unary test used here can be run by the original
pure first-order membership interpreter. -/
theorem D.formula {r : M.obj → Prop} (h : D (base M) r) :
    ∃ (φ : Formula) (s : Nat → M.obj), ∀ x,
      φ.holds M.mem (push x s) ↔ r x := by
  obtain ⟨l,h,d⟩ := h
  obtain ⟨s,hs⟩ := extract l h
  obtain ⟨φ,e⟩ := d id (fun i x => push x s i) hs
  exact ⟨φ,s,e⟩

theorem play_iff (M : Model.{u}) (z : M.obj) :
    (∃ p q, pairPlay (M:=M) p q z) ↔
    ∃ f g, Graph (val M f) f ∧ Graph (val M g) g ∧ z = M.ordered f g := by
  constructor
  · rintro ⟨p,q,f,g,h,k,e⟩; exact ⟨f,g,by rwa [h.fun_eq],by rwa [k.fun_eq],e⟩
  · rintro ⟨f,g,h,k,e⟩; exact ⟨_,_,f,g,h,k,e⟩

theorem quant_plays (P : Fn M → Fn M → Prop) :
    (∀ p q, Inside p → Inside q → P p q) ↔
    ∀ a b, Graph (val M a) a → Graph (val M b) b → P (val M a) (val M b) := by
  constructor
  · exact fun h a b f g => h _ _ ⟨_,f⟩ ⟨_,g⟩
  · rintro h p q ⟨a,f⟩ ⟨b,g⟩
    have e := h a b (by rwa [f.fun_eq]) (by rwa [g.fun_eq])
    rwa [f.fun_eq,g.fun_eq] at e

theorem quant_strategy (P : Fn M → Prop) :
    (∃ s, Inside s ∧ P s) ↔ ∃ a, Graph (val M a) a ∧ P (val M a) := by
  constructor
  · rintro ⟨s,⟨a,g⟩,e⟩; exact ⟨a,by rwa [g.fun_eq],by rwa [g.fun_eq]⟩
  · rintro ⟨f,h,e⟩; exact ⟨_,⟨_,h⟩,e⟩

def GameAD (M : Model.{u}) (W : M.obj) :=
  (∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z) → Wins M W True ∨ Wins M W False

theorem D.game (h : V A f) : D A (fun a => GameAD M (f a)) := by
  unfold GameAD Wins
  simp only [play_iff M]
  simp only [quant_strategy,quant_plays,pairPlay,ite_true,ite_false,iff_true,iff_false]
  fpure

theorem ad_formula (M : Model.{u}) :
    ∃ (φ : Formula) (s : Nat → M.obj), ∀ W,
      φ.holds M.mem (push W s) ↔ GameAD M W :=
  D.formula (D.game (V.root M))

theorem quotient (M : Model.{u}) :
    ∃ D G : M.obj, (∀ d, M.mem d D ↔ ∃ r : Real M, d = degree r) ∧
      ∀ z, M.mem z G ↔ ∃ r : Real M, z = M.ordered r.v (degree r) := by
  have h := V.degree (RV.view (V.root M))
  obtain ⟨D,d⟩ := replace (M.power M.omega) h
  obtain ⟨G,g⟩ := replace (M.power M.omega) ((V.root M).ord h)
  refine ⟨D,G,fun z => (d z).trans ⟨?_,?_⟩,fun z => (g z).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,_,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨r,rfl⟩; exact ⟨r.v,(M.power_spec _ _).mpr r.sub,by rw [view_eq]⟩
  · rintro ⟨x,hx,rfl⟩
    let r : Real M := ⟨x,(M.power_spec _ _).mp hx⟩
    exact ⟨r,congrArg (fun y => M.ordered x (degree y)) (view_eq r)⟩
  · rintro ⟨r,rfl⟩; exact ⟨r.v,(M.power_spec _ _).mpr r.sub,by rw [view_eq]⟩

theorem RV.join {x y : Γ → Real M} (h : RV A x) (k : RV A y) :
    RV A (fun a => IU823FO.join (x a) (y a)) := by
  have e : (fun a => IU823FO.join (x a) (y a)) = fun a => tape (inter (x a) (y a)) :=
    funext fun a => join_eq _ _
  rw [e]
  apply FnV.tape
  have u : Num A.up (fun a => div2 (asN M a.2)) := by unfold div2 toggle; fx
  exact Num.cond (u.hi.eq (Num.const _)) (h.up.bit.call u.lo) (k.up.bit.call u.lo)

theorem D.allR {r : Γ → Real M → Prop}
    (d : D A.up (fun x => r x.1 (view M x.2))) : D A (fun x => ∀ n, r x n) :=
  (D.all (r:=fun a x => r a (view M x)) d).congr fun a =>
    ⟨fun h n => by simpa only [view_eq] using h n.v,fun h _ => h _⟩

def AtField (M : Model.{u}) (F : M.obj) (x : Real M) := read M F x.v
def IsField (M : Model.{u}) (F : M.obj) :=
  ∀ z, M.mem z F ↔ ∃ x : Real M, z = M.ordered x.v (AtField M F x)

theorem field_iff (I : Real M → M.obj) :
    Field I ↔ ∃ F, IsField M F ∧ I = AtField M F := by
  constructor
  · rintro ⟨F,h⟩
    have eq : AtField M F = I := by
      funext x
      apply pick_spec (p:=M.atPair F x.v) ((h _).mpr ⟨x,rfl⟩)
      intro y hy
      obtain ⟨a,e⟩ := (h _).mp hy
      obtain ⟨r,t⟩ := op_inj (M:=M) e
      rw [t,Real.ext r]
    exact ⟨F,by unfold IsField; rw [eq]; exact h,eq.symm⟩
  · rintro ⟨F,e,rfl⟩; exact ⟨_,e⟩

def Claim (M : Model.{u}) (F : M.obj) :=
  let I := AtField M F
  IsField M F →
    (∀ x d, M.mem d (I x) → ∃ a : Real M, d = degree a) →
    (∀ x, ∃ a : Real M, M.mem (degree a) (I x)) →
    (∀ x a b : Real M, TLe a b → M.mem (degree b) (I x) → M.mem (degree a) (I x)) →
    (∀ x a b : Real M, M.mem (degree a) (I x) → M.mem (degree b) (I x) →
      M.mem (degree (join a b)) (I x)) →
    (∀ r : Real M, ∃ b : Real M, ∀ x, TLe b x → M.mem (degree r) (I x)) →
    ∃ c : Real M, ∀ x, TLe c x → M.mem (degree x) (I x)
theorem claim_iff (M : Model.{u}) : Printed M ↔ (AD M → ∀ F, Claim M F) := by
  constructor
  · exact fun h ad F u => h ad _ ⟨F,u⟩
  · intro h ad I hi
    obtain ⟨F,d,rfl⟩ := (field_iff I).mp hi
    exact h ad _ d
set_option maxHeartbeats 1600000 in
theorem D.claim (h : V A f) : D A (fun a => Claim M (f a)) := by
  unfold Claim IsField AtField
  repeat' first | with_reducible apply D.allR | with_reducible apply RV.join |
    with_reducible apply V.degree | fo5

theorem claim_formula (M : Model.{u}) :
    ∃ (φ : Formula) (s : Nat → M.obj), ∀ F,
      φ.holds M.mem (push F s) ↔ Claim M F :=
  D.formula (D.claim (V.root M))

end IU823FO
