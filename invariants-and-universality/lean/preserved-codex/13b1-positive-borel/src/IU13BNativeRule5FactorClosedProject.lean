import IU13BNativeRule5FactorProjectionRead

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb

namespace IU13B1.RankClock.Rule5.Factor

variable {V : ZFCModel.{0}}

theorem elementary_sub {X Y j A B : V.obj}
    (e : Elementary V X Y j) (ty : V.isTrans Y) (aX : V.mem A X)
    (bX : V.mem B X) (h : V.sub A B) :
    V.sub (V.app j A) (V.app j B) := by
  have adm : Adm V (fun X q => ∀ x, V.mem x X → V.mem x (q 0) → V.mem x (q 1)) :=
    ((Emb.member V 2 0).imp (Emb.member V 2 1)).all 2
  have target := (e.transfer3 adm aX bX aX).mp (fun x _ => h x)
  exact fun x hx => target x (ty _ (e.1.2 _ aX).1 _ hx) hx

theorem elementary_atPair_image
    {X Y j P x y : V.obj} (e : Elementary V X Y j)
    (tx : V.isTrans X) (ty : V.isTrans Y) (pX : V.mem P X) (xX : V.mem x X) (yX : V.mem y X)
    (xy : V.atPair P x y) : V.atPair (V.app j P) (V.app j x) (V.app j y) := by
  have h := (e.transfer3 (derive_edge_adm V 0 1 2 (by decide) (by decide) (by decide)) pX xX yX).mp
    ((derive_edge_iff tx pX xX yX).mpr xy)
  exact (derive_edge_iff ty (e.1.2 _ pX).1 (e.1.2 _ xX).1 (e.1.2 _ yX).1).mp h

theorem model_word_eq_of_eval {k a b X : V.obj}
    (ha : V.Map a k X) (hb : V.Map b k X)
    (e : ∀ i, V.mem i k → V.app a i = V.app b i) : a = b := by
  apply V.laws.ext
  intro z
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := ha.1 _ hz
    rw [e i hi]
    exact (hb.2 _ hi).2
  · intro hz
    obtain ⟨i,hi,rfl⟩ := hb.1 _ hz
    rw [← e i hi]
    exact (ha.2 _ hi).2

private def ProjectReadIn (V : ZFCModel.{0}) (X C A R P : V.obj) :=
  ∀ s, V.mem s X → (V.mem s P ↔ V.mem s C ∧
    ∃ a, V.mem a X ∧ V.mem a A ∧ DeriveEdge V X R s a)

private theorem projectReadIn_adm (V : ZFCModel.{0}) :
    Adm V (fun X s => ProjectReadIn V X (s 0) (s 1) (s 2) (s 3)) := by
  have g := derive_edge_adm V 2 4 5 (by decide) (by decide) (by decide)
  refine ((Emb.member V 4 3).iff ((Emb.member V 4 0).and
    (((Emb.member V 5 1).and g).some 5)) |>.all 4).congr ?_
  intro X s
  simp (disch := decide) only [ProjectReadIn,Function.update_self,Function.update_of_ne]

/-- Genuine original existential-coordinate closure of the paired
relation family; the required witnesses are precisely the checked
finite-factor relational witness closure, not assumed elementarity. -/
theorem image_slice_project
    {X Y j A U n C TU D E P Q R i : V.obj} (e : Elementary V X Y j)
    (tx : V.isTrans X) (ty : V.isTrans Y)
    (aX : V.mem A X) (cX : V.mem C X) (dX : V.mem D X) (pX : V.mem P X)
    (rX : V.mem R X) (nX : V.mem n X) (iX : V.mem i X)
    (fi : V.app j i = i) (fn : V.app j n = n) (ni : V.mem i n)
    (src : codes V n A C) (trg : codes V n U TU)
    (into : V.sub TU (V.app j C)) (intoU : V.sub U (V.app j A))
    (dC : V.sub D C)
    (rel : V.Rel C A R (ReplaceRead V n D i))
    (wit : ∀ s a, V.Map s n U → V.mem a Y → V.atPair (V.app j R) s a →
      ∃ y, V.mem y U ∧ V.atPair (V.app j R) s y)
    (sl : ImageSlice V j TU D E) (old : project V n A D i P) (new : project V n U E i Q) :
    ImageSlice V j TU P Q := by
  have original : ProjectReadIn V X C A R P := by
    intro s sX
    constructor
    · intro sp
      obtain ⟨t,tD,sm,tm,ag⟩ := (old _).mp sp
      have sc := (src _).mpr sm
      have w := tm.2 _ ni
      have aY := tx _ aX _ w.1
      have rr : ReplaceRead V n D i s (V.app t i) := by
        refine ⟨t,tD,w.2,?_⟩
        intro k x y kn ki sk tk
        rw [← map_at sm sk,← map_at tm tk]
        exact ag _ kn ki
      exact ⟨sc,_,aY,w.1,(derive_edge_iff tx rX sX aY).mpr ((rel.2 _ _ sc w.1).mpr rr)⟩
    · rintro ⟨sc,a,ax,aa,sa⟩
      have rr := (rel.2 _ _ sc aa).mp ((derive_edge_iff tx rX sX ax).mp sa)
      obtain ⟨t,tD,_,read⟩ := rr
      have sm := (src _).mp sc
      have tm := (src _).mp (dC _ tD)
      exact (old _).mpr ⟨t,tD,sm,tm,fun k kn ki => read _ _ _ kn ki (sm.2 _ kn).2 (tm.2 _ kn).2⟩
  let params := push C (push A (push R (V.env P)))
  have parX : ∀ k, k < 4 → V.mem (params k) X := by
    intro k hk
    have ca : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases ca with rfl|rfl|rfl|rfl
    · exact cX
    · exact aX
    · exact rX
    · exact pX
  have image : ProjectReadIn V Y (V.app j C) (V.app j A) (V.app j R) (V.app j P) :=
    (elementary_transfer_parameters e (projectReadIn_adm V) 4 params pX parX).mp original
  have replace := elementary_replace_relation e tx ty cX aX rX nX dX iX fn fi rel
  have ud := elementary_sub e ty dX cX dC
  have tu : ∀ t, V.mem t (V.app j C) → V.Map t n (V.app j A) := by
    intro t tc
    have tY := ty _ (e.1.2 _ cX).1 _ tc
    have tm := (elementary_full_function_space e tx ty nX aX cX src _ tY).mp tc
    rw [fn] at tm
    exact tm
  intro s
  constructor
  · intro sq
    obtain ⟨t,tE,sm,tm,ag⟩ := (new _).mp sq
    have sTU := (trg _).mpr sm
    have sC := into _ sTU
    have sy := ty _ (e.1.2 _ cX).1 _ sC
    have tD := ((sl _).mp tE).2
    have va := (tm.2 _ ni).1
    have aa := intoU _ va
    have ay := ty _ (e.1.2 _ aX).1 _ aa
    have rr : ReplaceRead V n (V.app j D) i s (V.app t i) := by
      refine ⟨t,tD,(tm.2 _ ni).2,?_⟩
      intro k x y kn ki sx ty
      rw [← map_at sm sx,← map_at tm ty]
      exact ag _ kn ki
    exact ⟨sTU,(image _ sy).mpr ⟨sC,_,ay,aa,(derive_edge_iff ty (e.1.2 _ rX).1 sy ay).mpr
      ((replace _ _ sC aa).mpr rr)⟩⟩
  · rintro ⟨sTU,sp⟩
    have sC := into _ sTU
    have sy := ty _ (e.1.2 _ cX).1 _ sC
    have sm := (trg _).mp sTU
    obtain ⟨_,a,ay,_,sa⟩ := (image _ sy).mp sp
    obtain ⟨b,bU,sb⟩ := wit s a sm ay ((derive_edge_iff ty (e.1.2 _ rX).1 sy ay).mp sa)
    obtain ⟨t,tD,tb,read⟩ := (replace _ _ sC (intoU _ bU)).mp sb
    have tm := tu _ (ud _ tD)
    have ag : ∀ k, V.mem k n → k ≠ i → V.app s k = V.app t k := fun k kn ki =>
      read _ _ _ kn ki (sm.2 _ kn).2 (tm.2 _ kn).2
    have tU : V.Map t n U := by
      refine ⟨tm.1,fun k kn => ⟨?_,(tm.2 _ kn).2⟩⟩
      by_cases e : k = i
      · subst k
        exact (map_at tm tb).symm ▸ bU
      · exact (ag _ kn e) ▸ (sm.2 _ kn).1
    exact (new _).mpr ⟨t,(sl _).mpr ⟨(trg _).mpr tU,tD⟩,sm,tU,ag⟩

end IU13B1.RankClock.Rule5.Factor
