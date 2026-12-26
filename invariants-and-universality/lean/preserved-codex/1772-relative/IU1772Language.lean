import IU1772Genuine
/-! First-order ground Separation. The only nonlogical abbreviations are fixed membership formulas. No parameter for a generic filter or external subset is permitted. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)


/-- A set of candidate names, closed under taking children and with well formed entries. -/
def ClosedNames (C A : ZFSet.{u}) := ∀ y ∈ A, ∀ e ∈ y, ∃ x ∈ A, ∃ p ∈ C, e = pair x p

def Cert (M C x : ZFSet.{u}) := ∃ A ∈ M, x ∈ A ∧ ClosedNames C A

/-- First-order variables in an extended context. -/
inductive More {A : Type (u+1)} (V : (A → ZFSet.{u}) → Prop) : (ZFSet.{u} × A → ZFSet.{u}) → Prop
  | new : More V Prod.fst
  | old {f} : V f → More V (fun w => f w.2)

inductive Param (M : ZFSet.{u}) : (ZFSet.{u} → ZFSet.{u}) → Prop
  | arg : Param M id
  | const {x} : x ∈ M → Param M (fun _ => x)

/-- A derivation tree for a finite formula. Besides equality and membership
we allow Kuratowski pairs, and the fixed first-order macros for name
certificates, equality and membership from the ground forcing package. -/
inductive Defin (M : ZFSet.{u}) : {A : Type (u+1)} → ((A → ZFSet.{u}) → Prop) → (A → Prop) → Prop
  | eq {A : Type (u+1)} {V : (A → ZFSet.{u}) → Prop} {x y : A → ZFSet.{u}} : V x → V y → Defin M V (fun w => x w = y w)
  | mem {A : Type (u+1)} {V : (A → ZFSet.{u}) → Prop} {x y : A → ZFSet.{u}} : V x → V y → Defin M V (fun w => x w ∈ y w)
  | pairIs {A : Type (u+1)} {V : (A → ZFSet.{u}) → Prop} {x y z : A → ZFSet.{u}} : V x → V y → V z → Defin M V (fun w => z w = pair (x w) (y w))
  | edge {A : Type (u+1)} {V : (A → ZFSet.{u}) → Prop} {x y z : A → ZFSet.{u}} : V x → V y → V z → Defin M V (fun w => pair (x w) (y w) ∈ z w)
  | cert {A : Type (u+1)} {V : (A → ZFSet.{u}) → Prop} {c x : A → ZFSet.{u}} : V c → V x → Defin M V (fun w => Cert M (c w) (x w))
  | fe {A : Type (u+1)} {V : (A → ZFSet.{u}) → Prop} {c o p x y : A → ZFSet.{u}} : V c → V o → V p → V x → V y →
      Defin M V (fun w => EqFormula.Forced M (c w) (o w) (p w) (x w) (y w))
  | fm {A : Type (u+1)} {V : (A → ZFSet.{u}) → Prop} {c o p x y : A → ZFSet.{u}} : V c → V o → V p → V x → V y →
      Defin M V (fun w => DecisionFormula.Member M (c w) (o w) (p w) (x w) (y w))
  | conj {A : Type (u+1)} {V : (A → ZFSet.{u}) → Prop} {f g : A → Prop} : Defin M V f → Defin M V g → Defin M V (fun w => f w ∧ g w)
  | disj {A : Type (u+1)} {V : (A → ZFSet.{u}) → Prop} {f g : A → Prop} : Defin M V f → Defin M V g → Defin M V (fun w => f w ∨ g w)
  | neg {A : Type (u+1)} {V : (A → ZFSet.{u}) → Prop} {f : A → Prop} : Defin M V f → Defin M V (fun w => ¬ f w)
  | ex {A : Type (u+1)} {V : (A → ZFSet.{u}) → Prop} {f : ZFSet.{u} × A → Prop} : Defin M (More V) f →
      Defin M V (fun w => ∃ x ∈ M, f (x,w))

def Separation (M : ZFSet.{u}) := ∀ {X : ZFSet.{u}}, X ∈ M → ∀ {f}, Defin M (Param M) f →
  ∃ Y ∈ M, ∀ z ∈ M, z ∈ Y ↔ z ∈ X ∧ f z

structure GroundZF (M : ZFSet.{u}) : Prop where
  basic : ModelsGround M
  sep : Separation M

variable (B : GroundZF M)

include P B in
theorem cut {X : ZFSet.{u}} (hX : X ∈ M) {f} (hf : Defin M (Param M) f) :
    ∃ Y ∈ M, ∀ z, z ∈ Y ↔ z ∈ X ∧ f z := by
  obtain ⟨Y,hY,h⟩ := B.sep hX hf
  exact ⟨Y,hY,fun z => ⟨fun hz => (h z (P.down hY hz)).mp hz,
    fun hz => (h z (P.down hX hz.1)).mpr hz⟩⟩

theorem closed_sound {A : ZFSet.{u}} (h : ClosedNames P.carrier A) {x : ZFSet.{u}} (hx : x ∈ A) :
    HereditaryName P x := by
  rw [hereditaryName_iff]
  intro e he
  obtain ⟨z,hz,p,hp,rfl⟩ := h x hx e he
  exact ⟨z,⟨p,hp⟩,rfl,closed_sound h hz⟩
termination_by x.rank
decreasing_by exact child_rank he

include B in
theorem certified {x : ZFSet.{u}} (hx : x ∈ M) : Cert M P.carrier x ↔ HereditaryName P x := by
  constructor
  · rintro ⟨A,_,ha,h⟩
    exact closed_sound P h ha
  intro hn
  have base := B.basic.checkFragment P
  obtain ⟨T,hT,ht,tr⟩ := transitiveCover P base hx
  obtain ⟨D,hD,hd⟩ := cut P B hT (.cert (.const P.carrier_mem) .arg)
  have inD : ∀ y ∈ T, HereditaryName P y → y ∈ D := by
    intro y hy hny
    induction y using WellFounded.induction (InvImage.wf (fun z : ZFSet.{u} => z.rank) wellFounded_lt) with
    | h y ih =>
      apply (hd y).mpr
      have ym := P.down hT hy
      refine ⟨hy,D ∪ {y},base.union hD (base.singleton ym),mem_union.mpr
        (.inr (mem_singleton.mpr rfl)),?_⟩
      intro b hb e he
      rcases mem_union.mp hb with hb|hb
      · obtain ⟨_,A,hA,ha,hc⟩ := (hd b).mp hb
        obtain ⟨w,hw,p,hp,rfl⟩ := hc b ha e he
        have wt := tr _ (tr _ (tr _ (hd b |>.mp hb).1 _ he) _ (mem_insert _ _)) _
          (mem_singleton.mpr rfl)
        exact ⟨w,mem_union.mpr (.inl ((hd w).mpr ⟨wt,A,hA,hw,hc⟩)),p,hp,rfl⟩
      · obtain rfl := mem_singleton.mp hb
        obtain ⟨w,p,rfl,hw⟩ := (hereditaryName_iff P _).mp hny _ he
        have wt := tr _ (tr _ (tr _ hy _ he) _ (mem_insert _ _)) _ (mem_singleton.mpr rfl)
        exact ⟨w,mem_union.mpr (.inl (ih w (child_rank he) wt hw)),_,p.property,rfl⟩
  exact ((hd x).mp (inD x ht hn)).2

end MixedBV.Ground.Relative
end
