import CohenInternal.Fibers
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Listing.Path (eqD timeD)

theorem fresh_depth (h : ∀ i, X ≠ atTime M T i) (n : N M) :
    ∃ d, ∀ i, i < n → ¬Agree X (atTime M T i) d := by
  let F := fun i j => bit X j ≠ bit (atTime M T i) j
  have d {Γ : Type u} {C : Ctx M Γ} {I J : Γ → N M} (i : Num C I) (j : Num C J) :
      D C (fun z => F (I z) (J z)) :=
    ((bitD (RV.const _) j).eq (bitD (timeD (V.const _) i) j)).neg
  have u : Inside (fun i => minim (F i)) :=
    graph_exists (minD (d (Num.norm (V.root M)).up (Num.norm (V.last _))))
  obtain ⟨k,t⟩ := finite_bound u n
  refine ⟨S k,fun i l a => ?_⟩
  have y : ∃ j, F i j := not_forall.mp fun e => h i (Real.by_bit e)
  exact (min_spec (P:=F i) (fun j => d (Num.const i) j) y).1
    (a _ (ltS.mpr (t i l)))

def Samples (p : Op M) (B : Real M) (w : N M) (P : Real M → Prop) (n k : N M) (T V : M.obj) :=
  (∀ i, i < n → InCyl (atTime M T i) w ∧ P (atTime M T i) ∧
    Fiber p B (atTime M V i) (atTime M T i)) ∧
  ∀ i j, i < j → j < n → ¬Agree (atTime M V j) (atTime M V i) k

theorem samplesD (p : Op M) (B : Real M) (w : N M) (d : Region M P₁)
    (n : Num C I) (k : Num C J) (t : V C F) (v : V C K) :
    D C (fun z => Samples p B w P₁ (I z) (J z) (F z) (K z)) := by
  apply D.and
  · apply D.allN
    let i := Num.norm (V.last C)
    let g := timeD t.up i
    exact (i.lt n.up).imp ((inCylD g (Num.const _)).and
      ((d g).and (fiberD p B (timeD v.up i) g)))
  apply D.allN;apply D.allN
  let i := (Num.norm (V.last C)).up
  let j := Num.norm (V.last C.up)
  exact (i.lt j).imp ((j.lt n.up.up).imp
    (agreeD (timeD v.up.up j) (timeD v.up.up i) k.up.up).neg)

theorem samples_exist (ad : AD M) (d : Region M P₁) (v : Typical w P₁)
    (f : ∀ g, P₁ g → ∃ X, Fiber p B X g ∧ ¬TLe X B) (n : N M) :
    ∃ k T V, Samples p B w P₁ n k T V := by
  apply D.ind (r:=fun j => ∃ k T V, Samples p B w P₁ j k T V) _ _ _ n
  · apply D.exN; apply D.ex; apply D.ex
    exact samplesD p B w d (Num.norm (V.root M)).up.up.up
      (Num.norm (V.last (base M))).up.up (V.last (base M).up).up (V.last _)
  · exact ⟨0,M.empty,M.empty,fun i h => (lt0 _ h).elim,fun i j _ h => (lt0 _ h).elim⟩
  rintro j ⟨k,T,R,s,t⟩
  obtain ⟨g,X,h,y,a,b⟩ := fresh_output ad v f R
  obtain ⟨l,q⟩ := fresh_depth b j
  refine ⟨plus k l,push T j g,push R j X,?_,?_⟩
  · intro i u
    rcases ltS.mp u with rfl|z
    · simp only [push_spec,ite_true];exact ⟨h,y,a⟩
    simpa only [push_spec,ite_eq_right (ne_of_lt z)] using s i z
  intro i m z u c
  rcases ltS.mp u with rfl|r
  · simp only [push_spec,ite_true,ite_eq_right (ne_of_lt z)] at c
    exact q _ z (c.mono (leQ _ _))
  have l := IU823FO.trans z r
  simp only [push_spec,ite_eq_right (ne_of_lt r),ite_eq_right (ne_of_lt l)] at c
  exact t _ _ z r (c.mono (leP _ _))

end CohenWords.Internal
