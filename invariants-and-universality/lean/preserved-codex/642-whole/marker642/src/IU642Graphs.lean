import IU642Enumeration

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}


/-- Functions here are sets of ordered pairs in the original model. -/
def InternalMap (M : Model.{u}) (P : M.obj → Prop) (Q F : M.obj) :=
  (∀ e, M.mem e F → ∃ x y, P x ∧ M.mem y Q ∧ e = M.ordered x y) ∧
  (∀ x, P x → ∃ y, M.atPair F x y) ∧
  ∀ x y z, M.atPair F x y → M.atPair F x z → y = z

def Witness (M : Model.{u}) (D₀ : M.obj → M.obj → Prop) (Q F : M.obj) :=
  InternalMap M (D₀ Q) Q F ∧
  ∀ B, Full M B → ∀ d, M.mem d Q → ∃ t, D₀ B t ∧ M.atPair F t d

def Jonsson (M : Model.{u}) (D₀ : M.obj → M.obj → Prop) (Q : M.obj) :=
  ∀ F, InternalMap M (D₀ Q) Q F →
    ∃ B, Full M B ∧ ∃ d, M.mem d Q ∧ ∀ t, D₀ B t → ¬ M.atPair F t d

def UnorderedWitness (M : Model.{u}) (Q : M.obj) := ∃ F, Witness M (Triples M) Q F
def ThreeJonsson (M : Model.{u}) (Q : M.obj) := Jonsson M (Ordered3 M) Q
def FullJonsson (M : Model.{u}) (Q : M.obj) := Jonsson M (FiniteTuples M) Q

theorem Witness.neg {D₀ : M.obj → M.obj → Prop} {Q F : M.obj} (h : Witness M D₀ Q F) :
    ¬ Jonsson M D₀ Q := by
  intro k
  obtain ⟨B,u,d,v,t⟩ := k F h.1
  obtain ⟨w,p,q⟩ := h.2 B u d v
  exact t w p q

theorem graphMap {Q : M.obj} (q : X2 M Q) {P : M.obj → Prop}
    (domain : ∃ D₀, ∀ x, M.mem x D₀ ↔ P x)
    {f : M.obj → M.obj} (df : V (base M) f) :
    ∃ F, InternalMap M P Q F ∧ ∀ x, P x → M.atPair F x (readout M (f x)) := by
  obtain ⟨D₀,s⟩ := domain
  obtain ⟨F,g⟩ := replace D₀ ((V.root M).ord (dReadout df))
  have val (x) (h : P x) : M.atPair F x (readout M (f x)) :=
    (g _).mpr ⟨x,(s _).mpr h,rfl⟩
  refine ⟨F,⟨?_,fun x u => ⟨_,val x u⟩,?_⟩,val⟩
  · intro e u
    obtain ⟨x,h,t⟩ := (g e).mp u
    exact ⟨x,_,(s _).mp h,(q _).mpr (readout_color M (f x)),t⟩
  intro x y z u v
  obtain ⟨a,_,b⟩ := (g _).mp u
  obtain ⟨c,_,d⟩ := (g _).mp v
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) b
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) d
  rfl

theorem fullSubset {Q B : M.obj} (q : X2 M Q) (h : Full M B) : M.sub B Q := by
  obtain ⟨_,u⟩ := h
  exact fun b k => (q b).mpr (u.subset b k)

theorem tupleMono {Q B U : M.obj} {n : N M} (s : M.sub B Q) (h : Tuple M B n U) :
    Tuple M Q n U := ⟨fun i e => s _ (h.1 i e),h.2⟩

/-- In addition to the unordered witness, its same readout after forgetting
order gives graphs on all ordered triples and all finite injective tuples. -/
theorem graphs {Q : M.obj} (q : X2 M Q)
    (hit : ∀ B, Full M B → ∀ d, M.mem d Q → ∃ U, Triples M B U ∧ readout M U = d) :
    (∃ F, Witness M (Triples M) Q F ∧ ∀ U, Triples M Q U → M.atPair F U (readout M U)) ∧
    (∃ F, Witness M (Ordered3 M) Q F) ∧ (∃ F, Witness M (FiniteTuples M) Q F) := by
  obtain ⟨F,hf,f⟩ := graphMap q (triplesDomain M Q) (V.root M)
  obtain ⟨G,hg,g⟩ := graphMap q (orderedDomain M Q) (dTupleSet (V.root M))
  obtain ⟨H,hh,h⟩ := graphMap q (finiteDomain M Q) (dTupleSet (V.root M))
  refine ⟨⟨F,⟨hf,?_⟩,f⟩,⟨G,hg,?_⟩,⟨H,hh,?_⟩⟩
  · intro B u d v
    obtain ⟨U,p,rfl⟩ := hit B u d v
    exact ⟨U,p,f U ⟨fun x k => fullSubset q u x (p.1 x k),p.2⟩⟩
  · intro B u d v
    obtain ⟨U,p,rfl⟩ := hit B u d v
    obtain ⟨t,k,rfl⟩ := enumeration p
    exact ⟨t,k,g t (tupleMono (fullSubset q u) k)⟩
  intro B u d v
  obtain ⟨U,p,rfl⟩ := hit B u d v
  obtain ⟨t,k,rfl⟩ := enumeration p
  exact ⟨t,⟨_,k⟩,h t ⟨_,tupleMono (fullSubset q u) k⟩⟩
end IU823FO.CM642
