import YuPositiveTrees

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

variable {R : Real M → Real M → Prop}
def Slot (G : M.obj) (i : N M) (x y : Real M) :=
  (triple M).test (read M G i.v) (encode x,y)
def Domain (D : M.obj) (i : N M) (x : Real M) :=
  (plays M).test (read M D i.v) (encode x)
def chooseBit (G D : M.obj) (i : N M) (x : Real M) (j : N M) :=
  (∃ y, Slot G i x y ∧ bit y j = 1) ∨ (¬Domain D i x ∧ bit x j = 1)

theorem encodeD {r : Γ → Real M} (u : RV A r) :
    V A (fun z => (plays M).addr (encode (r z))) :=
  u.bit.graph.ord u.bit.graph

theorem chooseBitD {r : Γ → Real M} (G D : M.obj) (n : Num A i) (x : RV A r) (m : Num A j) :
    IU823FO.D A (fun z => chooseBit G D (i z) (r z) (j z)) := by
  apply IU823FO.D.or _ (((encodeD x).mem ((V.const D).rd n.v)).neg.and
    ((bitD x m).eq (Num.const _)))
  apply IU823FO.D.exR
  let y := RV.view (V.last A)
  exact (((encodeD x.up).ord y.v).mem ((V.const G).rd n.up.v)).and ((bitD y m.up).eq (Num.const _))

theorem chooseBit_code (dc : DC M) {G D : M.obj} (u : LN.Enumeration (lifted R) G D)
    (i j : N M) : Coded (cant M) (fun x => chooseBit G D i x j) := by
  apply coded_or
  · have s : Coded (sq M) (fun p => bit p.2 j = 1) :=
      on_square (R:=fun _ y => bit y j = 1) ((right dc).coord j)
    exact extract _ dc ((diagonal M).preimage
      (u.readback i _ ((liftPair M).preimage (to_borel _ s))))
  apply coded_and _ (coded_neg _ (extract _ dc ((diagonal M).preimage (u.domains.2.2 i).2)))
  exact whole (P:=fun x => bit x j = 1) ((input dc).coord j)

structure Generators (R : Real M → Real M → Prop) (F : N M → Real M → Real M) : Prop where
  defn : Fields F
  borel : ∀ i, RealMap (F i)
  edges : ∀ i x, F i x = x ∨ R x (F i x)
  covers : ∀ x y, R x y → ∃ i, F i x = y

theorem generators (dc : DC M) (b : Coded (sq M) (fun p => R p.1 p.2))
    (h : ∀ x, AtMostCountable M (R x)) : ∃ F, Generators R F := by
  obtain ⟨G,D,u⟩ := enumerate dc b h
  let F := fun i => form (chooseBit G D i)
  have d (i) : RuleIn (chooseBit G D i) := fun x j => chooseBitD G D (Num.const _) x j
  have a : Fields F := by
    intro Γ A i r n v
    apply FnV.tape
    exact Num.cond (chooseBitD G D n.up v.up (Num.norm (V.last _))) (Num.const _) (Num.const _)
  have e (i x y) (m : Slot G i x y) : F i x = y := by
    apply Real.by_bit
    intro j
    unfold F; rw [bit_eq,form_bit (d i)]
    refine ⟨?_,fun z => .inl ⟨_,m,z⟩⟩
    rintro (⟨s,l,w⟩|⟨l,_⟩)
    · rwa [← u.single i (encode x) s y l m]
    exact (l ((u.defined i (encode x)).mpr ⟨_,m⟩)).elim
  refine ⟨F,a,fun i => form_map (d i) (chooseBit_code dc u i),?_,?_⟩
  · intro i x
    by_cases m : Domain D i x
    · obtain ⟨y,p⟩ := (u.defined _ _).mp m
      right
      rw [e i x y p]
      exact (lifted_at R x y).mp (u.sound i _ p)
    left
    apply Real.by_bit
    intro j
    unfold F; rw [bit_eq,form_bit (d i)]
    exact ⟨fun v => v.elim (fun ⟨_,l,_⟩ => (m ((u.defined i _).mpr ⟨_,l⟩)).elim)
      And.right,fun z => .inr ⟨m,z⟩⟩
  intro x y t
  obtain ⟨i,p⟩ := (u.covers _ _).mp ((lifted_at R x y).mpr t)
  exact ⟨i,e _ _ _ p⟩

end IU8114.Transport
