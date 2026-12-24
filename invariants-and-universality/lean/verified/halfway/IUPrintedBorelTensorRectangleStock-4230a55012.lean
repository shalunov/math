module
public import IUPrintedBorelTensorAxisStock
public import JointGroupsGlobalAlternationExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical Cardinal Coordinates LevelDivision.Code LevelDivision SuccessiveRoots
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
open IU.Root.Ch17.JointGroups
noncomputable section

universe u

theorem bRectFinCases (i : Fin 2) : i=0 ∨ i=1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

def bRectPair {X : Fin 2→Type u} (x : X 0) (y : X 1) (i : Fin 2) : X i :=
  if h : (0 : Fin 2)=i then h ▸ x else ((bRectFinCases i).resolve_left (Ne.symm h)).symm ▸ y

theorem bRectPair_zero {X : Fin 2→Type u} (x : X 0) (y : X 1) :
    bRectPair x y 0=x := by simp [bRectPair]

theorem bRectPair_one {X : Fin 2→Type u} (x : X 0) (y : X 1) :
    bRectPair x y 1=y := by simp [bRectPair]

theorem bRectPair_eq {X : Fin 2→Type u} {f g : ∀ i,X i} (h₀ : f 0=g 0) (h₁ : f 1=g 1) : f=g :=
  funext fun i=>(bRectFinCases i).elim (fun h=>h.symm ▸ h₀) (fun h=>h.symm ▸ h₁)

theorem bRectPair_update0 {X : Fin 2→Type u} (p : ∀ i,X i) (x : X 0) :
    Function.update p 0 x=bRectPair x (p 1) :=
  bRectPair_eq (by simp [bRectPair_zero]) (by simp [bRectPair_one])

theorem bRectPair_update1 {X : Fin 2→Type u} (p : ∀ i,X i) (y : X 1) :
    Function.update p 1 y=bRectPair (p 0) y :=
  bRectPair_eq (by simp [bRectPair_zero]) (by simp [bRectPair_one])

abbrev BRectAxisOfNat (A B : Type) : ℕ→Type
  | 0 => A
  | _+1 => B

abbrev BRectAxes (A B : Type) (i : Fin 2) : Type := BRectAxisOfNat A B i.val

abbrev bRectAxisOfNat_add (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    (n : ℕ)→AddCommGroup (BRectAxisOfNat A B n)
  | 0 => inferInstanceAs (AddCommGroup A)
  | _+1 => inferInstanceAs (AddCommGroup B)

instance bRectAxes_add (A B : Type) [AddCommGroup A] [AddCommGroup B] (i : Fin 2) :
    AddCommGroup (BRectAxes A B i) := bRectAxisOfNat_add A B i.val

theorem bRectOne_neZero : (1 : Fin 2)≠0 := by decide

theorem bRectZero_neOne : (0 : Fin 2)≠1 := Ne.symm bRectOne_neZero

def rectToFixedMulti {A B : Type} [AddCommGroup A] [AddCommGroup B] (T : A→+B→+FixedAmbient) :
    MultilinearMap ℤ (BRectAxes A B) FixedAmbient := by
  exact {
    toFun := fun p=>T (p 0) (p 1)
    map_update_add' := by
      intro _ p i x y
      obtain rfl|rfl := bRectFinCases i
      · simp only [Function.update_self,Function.update_of_ne bRectOne_neZero,map_add,AddMonoidHom.add_apply]
      · simp only [Function.update_self,Function.update_of_ne bRectZero_neOne,map_add]
    map_update_smul' := by
      intro _ p i z x
      obtain rfl|rfl := bRectFinCases i
      · simp only [Function.update_self,Function.update_of_ne bRectOne_neZero]
        exact congrArg (fun f : B→+FixedAmbient=>f (p 1)) (T.map_zsmul z x)
      · simp only [Function.update_self,Function.update_of_ne bRectZero_neOne]
        exact (T (p 0)).map_zsmul z x }

def fixedMulti_toRect {W : Type} [AddCommGroup W]
    (T : MultilinearMap ℤ (fun _ : Fin 2=>W) FixedAmbient) : W→+W→+FixedAmbient :=
  AddMonoidHom.mk' (fun x=>AddMonoidHom.mk' (fun y=>T (bRectPair x y)) (by
    intro y z
    have h := T.map_update_add (bRectPair x (0 : W)) 1 y z
    simpa only [bRectPair_update1,bRectPair_zero] using h)) (by
    intro x y
    ext1 z
    have h := T.map_update_add (bRectPair (0 : W) z) 0 x y
    simpa only [AddMonoidHom.mk'_apply,AddMonoidHom.add_apply,bRectPair_update0,bRectPair_one] using h)

theorem fixedMulti_toRect_measurable {W : Type} [AddCommGroup W] [MeasurableSpace W]
    {T : MultilinearMap ℤ (fun _ : Fin 2=>W) FixedAmbient} (h : Measurable T) :
    Measurable (fun p : W×W=>fixedMulti_toRect T p.1 p.2) := by
  apply h.comp
  apply Measurable.of_eval
  intro i
  obtain rfl|rfl := bRectFinCases i
  · simpa only [bRectPair_zero] using (measurable_fst : Measurable (Prod.fst : W×W→W))
  · simpa only [bRectPair_one] using (measurable_snd : Measurable (Prod.snd : W×W→W))

def RectExact (K W : Type) [AddCommGroup W] (T : W→+W→+FixedAmbient) : Prop :=
  ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B], #A≤#K→#B≤#K→
    ∀ F : A→+B→+FixedAmbient, ∃ f : A→+W, ∃ g : B→+W,
      Injective f ∧ Injective g ∧ ∀ x y,T (f x) (g y)=F x y

set_option maxHeartbeats 1500000 in
theorem fixed_borel_integral_rectangle {K : Type}
    (hk : ℵ₀≤#K) (hkc : #K≤Cardinal.continuum) (hK : Kunen K) :
    ∃ T : TensorInput 1→+TensorInput 1→+FixedAmbient,
      Measurable (fun p : TensorInput 1×TensorInput 1=>T p.1 p.2) ∧ RectExact K _ T := by
  obtain ⟨F,hF,hU⟩ := fixed_borel_integral_tensor hk hkc hK 1
  refine ⟨fixedMulti_toRect F,fixedMulti_toRect_measurable hF,?_⟩
  intro A B _ _ ha hb g
  let X := BRectAxes A B
  let U := rectToFixedMulti g
  obtain ⟨e,ie,he⟩ := hU X (fun i=>by obtain rfl|rfl := bRectFinCases i; exact ha; exact hb) U
  refine ⟨(e 0).toAddMonoidHom,(e 1).toAddMonoidHom,ie 0,ie 1,fun a b=>?_⟩
  have h := he (bRectPair (X:=X) a b)
  have e' : (fun i=>e i (bRectPair (X:=X) a b i))=bRectPair (e 0 a) (e 1 b) := by
    funext i
    obtain rfl|rfl := bRectFinCases i
    · simp only [bRectPair_zero]
    · simp only [bRectPair_one]
  rw [e'] at h
  exact h

#print axioms fixed_borel_integral_rectangle

end
end InvariantsUniversality.BorelTensors
