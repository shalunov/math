import HiddenLC.Regular
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace HiddenLC.Internal
open CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}
open Listing.Path (atTime timeD)
open FirstJump.Prescribed.Internal (OneGeneric)
open Representation (indexed)
open Reading Listing.Lottery Listing.Lottery.Shift
variable {P₁ Q₁ : Real M → Prop} {x y : Γ → Real M} {K₀ : Γ → N M}
variable {L₀ : Series M} {u' v z t h l r : N M}

def Rich (p : Op M) (B : Real M) (w : N M) :=
  (∃ G X, InCyl G w ∧ Fiber p B X G ∧ ¬ TLe X B) ∧
    Typical w (fun Y => ∃ V, Fiber p B V Y)

theorem richD (p : Op M) (b : RV C x) (w : Num C I) :
    D C (fun z => Rich p (x z) (I z)) := by
  apply D.and
  · apply D.exR; apply D.exR
    let g := (RV.view (V.last C)).up
    let y := RV.view (V.last C.up)
    exact (inCylD g w.up.up).and
      ((Listing.Path.eqD (runD p (Listing.graphD (b.up.up.join g))) (Listing.graphD y)).and
        (D.TLe y b.up.up).neg)
  apply typicalD (Y:=fun z g => ∃ V, Fiber p (x z) V g) w
  apply D.exR
  let g := (RV.view (V.last C.up)).up
  let y := RV.view (V.last C.up.up)
  exact Listing.Path.eqD (runD p (Listing.graphD (b.up.up.up.join g))) (Listing.graphD y)

/-- Isolate one output from all *other* members of an internal finite list. -/
theorem separate_list (X : Real M) (T : M.obj) (n : N M) :
    ∃ k, ∀ i, i < n → Agree X (atTime M T i) k → X = atTime M T i := by
  let F := fun i j => bit X j ≠ bit (atTime M T i) j
  have d : SeqDef M F := fun i j =>
    ((bitD (RV.const _) j).eq (bitD (timeD (V.const _) i) j)).neg
  have u : Inside (fun i => minim (F i)) :=
    graph_exists (minD (d (Num.norm (V.root M)).up (Num.norm (V.last _))))
  obtain ⟨k,t⟩ := finite_bound u n
  refine ⟨S k,fun i l a => Real.by_bit ?_⟩
  intro j
  apply byContradiction;intro y
  exact (min_spec (SeqDef.row d i) (show ∃ t, F i t from ⟨j,y⟩)).1
    (a _ (ltS.mpr (t i l)))

theorem Rich.fresh (h : Rich p B w) (T : M.obj) (n : N M) :
    ∃ G X, InCyl G w ∧ Fiber p B X G ∧ ∀ i, i < n → X ≠ atTime M T i := by
  obtain ⟨⟨G,X,c,y,b⟩,D₀,d,m⟩ := h
  obtain ⟨k,a⟩ := separate_list X T n
  obtain ⟨q,g⟩ := trial p
  have f := (g _ _ y (Cyl X k)).mpr (own _ _)
  obtain ⟨u,l,t⟩ := child_complete _ _ c f
  apply byContradiction;intro no
  apply b
  apply fiber_below (w:=Cyl G u) (p:=p)
  refine ⟨D₀,d,fun H z r => ?_⟩
  obtain ⟨v,e⟩ := child_sound (t _ (refl _)) l r
  obtain ⟨Y,j⟩ := m H z v
  have x := agreeCyl ((g _ _ j _).mp e)
  have o : X = Y := by
    apply byContradiction;intro h
    apply no
    refine ⟨H,Y,v,j,fun i b u => h ?_⟩
    subst Y
    exact a i b x
  rwa [o]

theorem Rich.samples (h : Rich p B w) (n : N M) :
    ∃ k T V, Samples p B w (fun _ => True) n k T V := by
  apply D.ind (r:=fun j => ∃ k T V, Samples p B w (fun _ => True) j k T V) _ _ _ n
  · apply D.exN;apply D.ex;apply D.ex
    exact samplesD p B w (P₁:=fun _ => True) (fun r => (r.v.eq r.v).congr fun _ => by simp)
      (Num.norm (V.root M)).up.up.up (Num.norm (V.last (base M))).up.up (V.last (base M).up).up (V.last _)
  · exact ⟨0,M.empty,M.empty,fun _ h => (lt0 _ h).elim,fun _ _ _ h => (lt0 _ h).elim⟩
  rintro j ⟨k,T,R,s,t⟩
  obtain ⟨g,X,v,a,b⟩ := h.fresh R j
  obtain ⟨l,q⟩ := separate_list X R j
  refine ⟨plus k l,push T j g,push R j X,?_,?_⟩
  · intro i u
    rcases ltS.mp u with rfl|z
    · simp only [push_spec,ite_true];exact ⟨v,trivial,a⟩
    simpa only [push_spec,ite_eq_right (ne_of_lt z)] using s i z
  intro i m z u c
  rcases ltS.mp u with rfl|r
  · simp only [push_spec,ite_true,ite_eq_right (ne_of_lt z)] at c
    exact b _ z (q _ z (c.mono (leQ _ _)))
  have l := IU823FO.trans z r
  simp only [push_spec,ite_eq_right (ne_of_lt r),ite_eq_right (ne_of_lt l)] at c
  exact t _ _ z r (c.mono (leP _ _))


end HiddenLC.Internal
