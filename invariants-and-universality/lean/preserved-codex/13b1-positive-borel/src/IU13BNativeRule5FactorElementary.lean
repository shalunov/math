import IU13BNativeRule5FactorClosedProject

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000

open IU16410 IU16410.ZFCModel IU13B1.Large

namespace IU13B1.RankClock.Rule5.Factor

variable {V : ZFCModel.{0}}

/-- Actual nominal pre-collapse elementarity on the bounded original
domain. This constructs the one internal Closed witness algebra (not
an external finite-family surrogate), and therefore handles every
original internal natural arity and its exact least-algebra test. -/
theorem actual_factor_elementary
    {X Y j A U : V.obj} (e : Elementary V X Y j)
    (tx : V.isTrans X) (ty : V.isTrans Y) (aX : V.mem A X)
    (uA : V.sub U (V.app j A)) (capture : ∀ a, V.mem a A → V.mem (V.app j a) U)
    (natX : ∀ n, V.mem n V.omega → V.mem n X)
    (fix : ∀ n, V.mem n V.omega → V.app j n = n)
    (tupleBound : ∀ n C, V.mem n V.omega → codes V n A C → V.mem (V.power C) X)
    (relBound : ∀ n C D i R, V.mem n V.omega → codes V n A C →
      V.Rel C A R (ReplaceRead V n D i) → V.mem R X)
    (allTuple : ∀ n s, V.mem n V.omega → V.Map s n U → V.mem s Y)
    (wit : ∀ n s R a, V.mem n V.omega → V.Map s n U → V.mem R X →
      (∀ x y, V.atPair R x y → V.mem y A) → V.mem a Y →
      V.atPair (V.app j R) s a → ∃ y, V.mem y U ∧ V.atPair (V.app j R) s y) :
    ∃ J, Elementary V A U J ∧ ∀ a, V.mem a A → V.app J a = V.app j a := by
  obtain ⟨J,jr⟩ := V.relate A U (V.env j) (fun q => V.atPair (q 2) (q 0) (q 1)) (by sets16410)
  change V.Rel A U J (V.atPair j) at jr
  obtain ⟨jm,p⟩ := jr.map (by
    intro a aa
    have ax := tx _ aX _ aa
    exact ⟨_,capture _ aa,(e.1.2 _ ax).2,fun _ _ t => (map_at e.1 t).symm⟩)
  have app a (aa : V.mem a A) := (map_at e.1 (p _ aa)).symm
  refine ⟨J,⟨jm,?_ ,?_⟩,app⟩
  · intro a b aa ab eq
    rw [app _ aa,app _ ab] at eq
    exact e.2.1 _ _ (tx _ aX _ aa) (tx _ aX _ ab) eq
  · intro n nn C T src trg D E least s t sC tT fits
    have nX := natX _ nn
    have pX := tupleBound n C nn src
    have dIn L (lc : V.sub L C) : V.mem L X :=
      tx _ pX _ ((V.laws.power_spec _ _).mpr lc)
    have cX := dIn C (fun _ t => t)
    have uY : V.sub U Y := fun a au => ty _ (e.1.2 _ aX).1 _ (uA _ au)
    have into : V.sub T (V.app j C) := by
      intro v vt
      have m := (trg _).mp vt
      have vY := allTuple _ _ nn m
      have mm : V.Map v (V.app j n) (V.app j A) := by
        rw [fix _ nn]
        exact ⟨m.1,fun q qn => ⟨uA _ (m.2 _ qn).1,(m.2 _ qn).2⟩⟩
      exact (elementary_full_function_space e tx ty nX aX cX src _ vY).mpr mm
    have TY : V.sub T Y := fun v vt => allTuple _ _ nn ((trg _).mp vt)
    obtain ⟨H,Hr⟩ := original_image_relation_family e tx (U := T) pX
    have atoms (i l : V.obj) (ni : V.mem i n) (nl : V.mem l n) (P Q : V.obj) (b : Prop) (pa : atom V C P i l b) (qa : atom V T Q i l b) :
        V.atPair H P Q := by
      have pC : V.sub P C := fun x hx => ((pa _).mp hx).1
      have iw := V.omega_ord.1 _ nn _ ni
      have lw := V.omega_ord.1 _ nn _ nl
      exact (Hr _ _).mpr ⟨pC,image_slice_atom e tx ty aX cX (dIn _ pC)
        (natX _ iw) (natX _ lw) (fix _ iw) (fix _ lw) ni nl src trg into uY b pa qa⟩
    have hc : Closed V n A U C T H := by
      constructor
      · intro i l ni nl P Q isAtom
        exact isAtom.elim (fun e => atoms i l ni nl P Q True e.1 e.2)
          (fun e => atoms i l ni nl P Q False e.1 e.2)
      · intro P Q old L R mC mT
        obtain ⟨pC,sl⟩ := (Hr _ _).mp old
        have lC : V.sub L C := fun x hx => ((mC _).mp hx).1
        exact (Hr _ _).mpr ⟨lC,image_slice_minus e TY into cX (dIn _ pC) (dIn _ lC) sl mC mT⟩
      · intro P Q L R pq lr B W mC mT
        obtain ⟨pC,sl⟩ := (Hr _ _).mp pq
        obtain ⟨lC,sk⟩ := (Hr _ _).mp lr
        have bC : V.sub B C := fun x hx => pC _ ((mC _).mp hx).1
        exact (Hr _ _).mpr ⟨bC,image_slice_meet e TY (dIn _ pC) (dIn _ lC) (dIn _ bC) sl sk mC mT⟩
      · intro i ni P Q old L R mC mT
        obtain ⟨pC,sl⟩ := (Hr _ _).mp old
        have lC : V.sub L C := by
          intro x hx
          obtain ⟨_,_,map,_,_⟩ := (mC _).mp hx
          exact (src _).mpr map
        obtain ⟨B,br⟩ := actual_replace_relation V C A n P i
        have bx := relBound n C P i B nn src br
        have iw := V.omega_ord.1 _ nn _ ni
        have wb s a (sm : V.Map s n U) (ay : V.mem a Y) (sa : V.atPair (V.app j B) s a) :
            ∃ l, V.mem l U ∧ V.atPair (V.app j B) s l := by
          refine wit n s B a nn sm bx ?_ ay sa
          intro x y xy
          obtain ⟨u,v,uc,va,eq⟩ := br.1 _ xy
          obtain ⟨_,rfl⟩ := ordered_inj (M := V) eq
          exact va
        exact (Hr _ _).mpr ⟨lC,image_slice_project e tx ty aX cX (dIn _ pC) (dIn _ lC)
          bx nX (natX _ iw) (fix _ iw) (fix _ nn) ni src trg into uA pC br wb sl mC mT⟩
    obtain ⟨dc,sl⟩ := (Hr _ _).mp (least H hc)
    have sX := tx _ cX _ sC
    have s'c := (e.mem_iff sX cX).mpr sC
    have s'Y := ty _ (e.1.2 _ cX).1 _ s'c
    have s'm := (elementary_full_function_space e tx ty nX aX cX src _ s'Y).mp s'c
    rw [fix _ nn] at s'm
    have tmap := (trg _).mp tT
    have tm : V.Map t n (V.app j A) := ⟨tmap.1,fun q h =>
      ⟨uA _ (tmap.2 _ h).1,(tmap.2 _ h).2⟩⟩
    have sm := (src _).mp sC
    have te : t = V.app j s := model_word_eq_of_eval tm s'm (by
      intro q qn
      have qw := V.omega_ord.1 _ nn _ qn
      have vx := tx _ aX _ (sm.2 _ qn).1
      have g := elementary_atPair_image e tx ty sX (natX _ qw) vx (sm.2 _ qn).2
      rw [fix _ qw] at g
      exact (fits _ qn).trans ((app _ (sm.2 _ qn).1).trans (map_at s'm g).symm))
    rw [sl,and_iff_right tT,te,e.mem_iff sX (dIn _ dc)]

end IU13B1.RankClock.Rule5.Factor
