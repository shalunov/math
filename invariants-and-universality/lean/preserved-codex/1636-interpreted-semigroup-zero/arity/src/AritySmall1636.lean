import ArityPad1636

/-! The decoder is independent of the address set and the table.
The empty address set is allowed. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632 IU1633 IU1633.Names Steps
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
    {I K D J X Y Z G : Obj U}

theorem RepresentsAll.smaller (h : RepresentsAll I D X Z G) (j : Inj J K D)
    (y : FunctionSet Y I K) (z : FunctionSet Z I D) : RepresentsAll I K X Y G := by
  intro T ht
  obtain ⟨H,hi,along⟩ := lift_injection j y z
  have base : null U ∈ reals U :=
    (mem_power U ..).mpr (fun w hw => (not_null U w hw).elim)
  obtain ⟨B,hB,pad⟩ := pad_along hi ht base
  obtain ⟨L,hL,dec⟩ := h B hB
  obtain ⟨F,hF,hf⟩ := lift_product j.1 I
  obtain ⟨M,hM,comp⟩ := compose U hF hL
  refine ⟨M,hM,fun t hty => ?_⟩
  obtain ⟨w,hw,ew⟩ := hi.1.value hty
  obtain ⟨p,hp,lab,ok⟩ := dec w hw
  refine ⟨p,hp,?_,fun b eb => ok b (pad t w b ew eb)⟩
  intro i hi' a c ea ec
  obtain ⟨b,_,eb⟩ := j.1.value (((y t).mp hty).bounds ea).2
  exact comp _ _ _ (hf i hi' a b eb) (lab i hi' b c (along t w ew i a b ea eb) ec)

theorem reindex {R : Obj U} (e : Equip D R) (j : Inj J K R) : ∃ F, Inj F K D := by
  obtain ⟨B,s,i⟩ := e
  obtain ⟨G,g,r⟩ := inverse U s i
  obtain ⟨F,f,k⟩ := compose U j.1 g
  refine ⟨F,f,fun x hx y hy z ex ey => ?_⟩
  obtain ⟨a,ha,ea⟩ := j.1.value hx
  obtain ⟨b,hb,eb⟩ := j.1.value hy
  obtain ⟨u,_,eu⟩ := g.value ha
  obtain ⟨v,_,ev⟩ := g.value hb
  rw [← f.unique ex (k _ _ _ ea eu)] at eu
  rw [← f.unique ey (k _ _ _ eb ev)] at ev
  rw [s.1.unique ((r ..).mpr eu) ((r ..).mpr ev)] at ea
  exact j.2 _ hx _ hy b ea eb

def UniformOperation {V : Ultra A} (I c : Obj V) :=
  ∃ X Y G, c = opair X (opair Y G) ∧ FunctionSet X I (reals V) ∧
    FunctionSet Y I (card V lam) ∧ TupleMeasurable I X G ∧
    ∀ K J, Inj J K (reals V) → ∀ Z, FunctionSet Z I K → RepresentsAll I K X Z G

theorem MeasurableOperation.uniform {c : Obj U} (m : MeasurableOperation I c)
    (e : Equip (card U lam) (reals U)) : UniformOperation I c := by
  obtain ⟨X,Y,G,r,x,y,g,h⟩ := m
  refine ⟨_,_,_,r,x,y,g,fun K J j Z z => ?_⟩
  obtain ⟨F,hf⟩ := reindex e j
  exact h.smaller hf z y
end IU.Model1636.Extension
