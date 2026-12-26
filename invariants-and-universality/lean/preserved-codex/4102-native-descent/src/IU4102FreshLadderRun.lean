import IU4102FreshLadder
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def FreshRun (w t S b q f : V) : Prop :=
  fam f (el w) ∧ ∀ n y, n ∈ w → val f n y → ∃ R, past f n R ∧ ChosenFresh w t S b q n R y

def freshRunF (w t S b q f : Nat) : F :=
  both (rankFamF w f) <| .all <| .all <| .imp (.mem 1 (w+2)) <| .imp (valF (f+2) 1 0) <|
    ex (both (pastF (f+3) 2 0) (chosenFreshF (w+3) (t+3) (S+3) (b+3) (q+3) 2 0 1))

theorem freshRunS (s : Nat → V) (w t S b q f : Nat) :
    sat (freshRunF w t S b q f) s ↔ FreshRun (s w) (s t) (s S) (s b) (s q) (s f) := by
  simp only [freshRunF,FreshRun,andS,rankFamS,sat,valS,exS,pastS,chosenFreshS,push]

theorem freshRunRec (w t S b q f : V) :
    FreshRun w t S b q f ↔ RecGraph freshProgram (freshEnvironment w t S b q) w f := by
  unfold FreshRun RecGraph
  refine and_congr_right fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun y => imp_congr_right fun _ =>
    imp_congr_right fun _ => exists_congr fun R =>
      and_congr_right fun _ => (freshProgramS w t S b q i R y).symm

theorem freshRunVal {w t S b q f n y : V} (h : FreshRun w t S b q f) (ny : val f n y) :
    ∃ R, past f n R ∧ y ∈ t ∧ FreshAbove S b q n R y := by
  have nw := (typed h.1 ny).1
  obtain ⟨R,r,e⟩ := h.2 n y nw ny
  exact e.elim (fun ⟨_,h'⟩ => ⟨R,r,h'.1,h'.2.1⟩) (fun h' => (h'.1 nw).elim)

theorem freshRunCorrect {w t S b q f : V} (ot : ord t) (hq : maps q w t)
    (cof : ∀ x, x ∈ t → ∃ n y, val q n y ∧ x ∈ y)
    (run : FreshRun w t S b q f) :
    IncreasingLadder w t f ∧ ∀ n y, val f n y → y ∈ S ∧ b ∈ y := by
  have hf : maps f w t := retype run.1 (fun _ _ ny => (freshRunVal run ny).choose_spec.2.1)
  refine ⟨⟨hf,?_,?_⟩,?_⟩
  · intro n m x y nx my nm
    obtain ⟨R,r,_,d⟩ := freshRunVal run my
    exact d.2.2.2 n x ((valPast r).mpr ⟨nm,nx⟩)
  · intro x xt
    obtain ⟨n,y,ny,xy⟩ := cof x xt
    obtain ⟨u,nu⟩ := total hf (typed hq ny).1
    have up := (freshRunVal run nu).choose_spec.2.2.2.2.1 y ny
    exact ⟨n,u,nu,ot.2 u (typed hf nu).2 y up x xy⟩
  · intro n y ny
    obtain ⟨_,_,_,d⟩ := freshRunVal run ny
    exact ⟨d.1,d.2.1⟩

theorem freshRunExists (H : ZF V) {w t S b q : V} (hw : omega w) (ot : ord t)
    (bt : b ∈ t) (unbounded : ∀ x, x ∈ t → ∃ y, y ∈ t ∧ y ∈ S ∧ x ∈ y)
    (hq : maps q w t) :
    ∃ f, ∀ f', FreshRun w t S b q f' ↔ f' = f := by
  have ow := omegaOrd H hw
  have tot := freshLadderTotal H hw ot bt unbounded hq
  obtain ⟨f,hf⟩ := internalFunctionalRecursion H ow tot w (.inr rfl)
  exact ⟨f,fun f' => ⟨fun h' => recUnique H ow (.inr rfl) tot ((freshRunRec _ _ _ _ _ _).mp h') hf,
    fun e => e.symm ▸ (freshRunRec _ _ _ _ _ _).mpr hf⟩⟩

def CofinalReference (w t I b r : V) : Prop :=
  maps r w t ∧ ∀ n y, val r n y ↔ n ∈ w ∧ cofinalAt I t b n y

def cofinalReferenceF (w t I b r : Nat) : F :=
  both (mapsF r w t) <| .all <| .all <| iffF (valF (r+2) 1 0)
    (both (.mem 1 (w+2)) (cofinalAtF (I+2) (t+2) (b+2) 1 0))

theorem cofinalReferenceS (s : Nat → V) (w t I b r : Nat) :
    sat (cofinalReferenceF w t I b r) s ↔ CofinalReference (s w) (s t) (s I) (s b) (s r) := by
  simp only [cofinalReferenceF,CofinalReference,andS,mapsS,sat,iffS,valS,cofinalAtS,push]

theorem cofinalReferenceExists (H : ZF V) {w a t I b : V} (hw : omega w) (ha : ord a)
    (hI : maps I a w) (ii : inj I) (ta : le t a) (lt : lim t) (bt : b ∈ t) :
    ∃ r, (∀ r', CofinalReference w t I b r' ↔ r' = r) ∧
      ∀ x, x ∈ t → ∃ n y, val r n y ∧ x ∈ y := by
  obtain ⟨r,gr,er,_,_,cr⟩ := cofinalSequence H hw ha hI ii (leOrd ha ta) lt ta bt
  exact ⟨r,fun r' => ⟨fun ⟨g',e'⟩ => graphValUnique H g' gr
    (fun n y => (e' n y).trans (er n y).symm),fun e => e.symm ▸ ⟨gr,er⟩⟩,cr⟩

end IU4102.Native
