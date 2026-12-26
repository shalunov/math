import IU4102LimitValues
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Each rank is labeled by its actual set of values on the full raw carrier.
This interface does not require injective rosters. -/
def RankLabels (X a F : V) : Prop :=
  fam F (el a) ∧ ∀ i f, val F i f → fam f (el X)

def LabelAgree (F i x y : V) : Prop :=
  ∃ A, rel F i x A ∧ rel F i y A

def labelAgreeF (B i x y : Nat) : F :=
  ex (both (relF (B+1) (i+1) (x+1) 0) (relF (B+1) (i+1) (y+1) 0))

theorem labelAgreeS (s : Nat → V) (B i x y : Nat) :
    sat (labelAgreeF B i x y) s ↔ LabelAgree (s B) (s i) (s x) (s y) := by
  simp only [labelAgreeF,LabelAgree,exS,andS,relS,push]

def TopAgreement (F a x y : V) : Prop := ∀ i, i ∈ a → LabelAgree F i x y

/-- This is the ordinary algebraic quotient condition, not an interval
bound, a choice of representatives or the Borel canonization theorem. -/
def LabelQuotient (X D a F p : V) : Prop :=
  graph p (el X) (el D) ∧ onto p (el D) ∧
    ∀ x y, x ∈ X → y ∈ X → (kernel p x y ↔ TopAgreement F a x y)

theorem labelRefl {X a F i x : V} (A : RankLabels X a F) (hi : i ∈ a) (hx : x ∈ X) :
    LabelAgree F i x x := by
  obtain ⟨f,hf⟩ := total A.1 hi
  obtain ⟨r,hr⟩ := total (A.2 i f hf) hx
  exact ⟨r,⟨f,hf,hr⟩,⟨f,hf,hr⟩⟩

theorem labelSymm {F i x y : V} (h : LabelAgree F i x y) : LabelAgree F i y x := by
  obtain ⟨A,k,l⟩ := h
  exact ⟨A,l,k⟩

theorem labelTrans {X a F i x y z : V} (A : RankLabels X a F)
    (u : LabelAgree F i x y) (v : LabelAgree F i y z) : LabelAgree F i x z := by
  obtain ⟨P,xP,f,hf,yP⟩ := u
  obtain ⟨Q,⟨g,hg,yQ⟩,zQ⟩ := v
  have e := unique A.1 hg hf
  subst g
  have d := unique (A.2 i f hf) yP yQ
  exact ⟨P,xP,d.symm ▸ zQ⟩

def LabelLift (F p i u v : V) : Prop :=
  ∃ x y, val p x u ∧ val p y v ∧ LabelAgree F i x y

def labelLiftF (B p i u v : Nat) : F :=
  ex (ex (both (valF (p+2) 1 (u+2))
    (both (valF (p+2) 0 (v+2)) (labelAgreeF (B+2) (i+2) 1 0))))

theorem labelLiftS (s : Nat → V) (B p i u v : Nat) :
    sat (labelLiftF B p i u v) s ↔ LabelLift (s B) (s p) (s i) (s u) (s v) := by
  simp only [labelLiftF,LabelLift,exS,andS,valS,labelAgreeS,push]

theorem labelLiftExact {X D a F p i x y u v : V}
    (A : RankLabels X a F) (q : LabelQuotient X D a F p)
    (hi : i ∈ a) (xu : val p x u) (yv : val p y v) :
    LabelLift F p i u v ↔ LabelAgree F i x y := by
  constructor
  · rintro ⟨s,t,su,tv,st⟩
    have xs := (q.2.2 x s (typed q.1 xu).1 (typed q.1 su).1).mp ⟨u,xu,su⟩ i hi
    have ty := (q.2.2 t y (typed q.1 tv).1 (typed q.1 yv).1).mp ⟨v,tv,yv⟩ i hi
    exact labelTrans A xs (labelTrans A st ty)
  · intro xy
    exact ⟨x,y,xu,yv,xy⟩

/-- The formula can be populated either by literal raw-rank kernels or
their transported kernels on the same internal quotient. -/
def SelectRank (F p i u v : V) (raw : Bool) : Prop :=
  if raw then LabelAgree F i u v else LabelLift F p i u v

def selectRankF (B p i u v : Nat) (raw : Bool) : F :=
  if raw then labelAgreeF B i u v else labelLiftF B p i u v

theorem selectRankS (s : Nat → V) (B p i u v : Nat) (raw : Bool) :
    sat (selectRankF B p i u v raw) s ↔ SelectRank (s B) (s p) (s i) (s u) (s v) raw := by
  cases raw <;> simp only [selectRankF,SelectRank,Bool.false_eq_true,ite_false,ite_true,
    labelAgreeS,labelLiftS]

def LabelRow (D F p i H : V) (raw : Bool) : Prop :=
  ∀ r, r ∈ H ↔ ∃ u v, u ∈ D ∧ v ∈ D ∧ pair r u v ∧
    SelectRank F p i u v raw

def labelRowF (D B p i H : Nat) (raw : Bool) : F :=
  .all (iffF (.mem 0 (H+1)) (ex (ex (both (.mem 1 (D+3))
    (both (.mem 0 (D+3)) (both (pairF 2 1 0)
      (selectRankF (B+3) (p+3) (i+3) 1 0 raw)))))))

theorem labelRowS (s : Nat → V) (D B p i H : Nat) (raw : Bool) :
    sat (labelRowF D B p i H raw) s ↔ LabelRow (s D) (s B) (s p) (s i) (s H) raw := by
  simp only [labelRowF,LabelRow,sat,iffS,exS,andS,pairS,selectRankS,push]

theorem labelRowExists (H : ZF V) (D B p i : V) (raw : Bool) :
    ∃ R, ∀ S, LabelRow D B p i S raw ↔ S = R := by
  obtain ⟨A,bnd⟩ := pairBound H D D
  obtain ⟨R,hR⟩ := sep H A
    (fun r => ∃ u v, u ∈ D ∧ v ∈ D ∧ pair r u v ∧ SelectRank B p i u v raw)
    (ex (ex (both (.mem 1 3)
      (both (.mem 0 3) (both (pairF 2 1 0) (selectRankF 4 5 6 1 0 raw))))))
    (push D (push B (push p fun _ => i)))
    (by intro; simp only [exS,andS,sat,pairS,selectRankS,push])
  have e : LabelRow D B p i R raw := fun r => (hR r).trans
    (and_iff_right_of_imp fun ⟨u,v,hu,hv,k,_⟩ => bnd u v r hu hv k)
  exact ⟨R,fun S => ⟨fun h => ext H fun r => (h r).trans (e r).symm,fun k => k.symm ▸ e⟩⟩

theorem labelFamily (H : ZF V) (D B p a : V) (raw : Bool) :
    ∃ R, fam R (el a) ∧
      ∀ i u v, i ∈ a → (rel R i u v ↔ u ∈ D ∧ v ∈ D ∧ SelectRank B p i u v raw) := by
  obtain ⟨R,hR,er⟩ := makeGraph (A := el a) (B := fun _ => True)
    H ⟨a,fun _ => Iff.rfl⟩ (fun i r => LabelRow D B p i r raw)
    (ex (both (pairF 1 2 0) (labelRowF 3 4 5 2 0 raw)))
    (push D (push B fun _ => p)) (by intros; simp only [exS,andS,pairS,labelRowS,push])
    (fun _ _ _ _ => trivial) (fun i _ => labelRowExists H D B p i raw)
  refine ⟨R,hR,fun i u v hi => ⟨?_,?_⟩⟩
  · rintro ⟨S,si,r,hr,rp⟩
    obtain ⟨b,c,hb,hc,rbc,h⟩ := (((er i S).mp si).2 r).mp hr
    obtain ⟨rfl,rfl⟩ := pairInj rp rbc
    exact ⟨hb,hc,h⟩
  · rintro ⟨hu,hv,e⟩
    obtain ⟨S,hS⟩ := labelRowExists H D B p i raw
    obtain ⟨r,hr⟩ := pairExists H u v
    have h := (hS S).mpr rfl
    exact ⟨S,(er i S).mpr ⟨hi,h⟩,r,(h r).mpr ⟨u,v,hu,hv,hr,e⟩,hr⟩

/-- Internal Replacement builds the raw and transported relation banks from
the actual rank labels. The diagram quotient's algebraic compatibility,
including all cuts and top separation, is proved without selecting raw
representatives; no interval embedding is asserted. -/
theorem prefixReadout (H : ZF V) {X D a F p : V}
    (oa : ord a) (A : RankLabels X a F) (q : LabelQuotient X D a F p) :
    ∃ R P, fam R (el a) ∧ fam P (el a) ∧
      (∀ i x y, i ∈ a → (rel R i x y ↔ x ∈ X ∧ y ∈ X ∧ LabelAgree F i x y)) ∧
      (∀ i u v, i ∈ a → (rel P i u v ↔ u ∈ D ∧ v ∈ D ∧ LabelLift F p i u v)) ∧
      (∀ j, le j a → ∀ x y u v, val p x u → val p y v → (meet R j x y ↔ meet P j u v)) ∧
      (∀ u v, u ∈ D → v ∈ D → (meet P a u v ↔ u = v)) := by
  obtain ⟨R,rR,eR⟩ := labelFamily H X F p a true
  obtain ⟨P,pP,eP⟩ := labelFamily H D F p a false
  have er (i x y : V) (hi : i ∈ a) : rel R i x y ↔ x ∈ X ∧ y ∈ X ∧ LabelAgree F i x y := by
    simpa only [SelectRank,ite_true] using eR i x y hi
  have ep (i u v : V) (hi : i ∈ a) : rel P i u v ↔ u ∈ D ∧ v ∈ D ∧ LabelLift F p i u v := by
    simpa only [SelectRank,Bool.false_eq_true,ite_false] using eP i u v hi
  have read (j : V) (ja : le j a) (x y u v : V) (xu : val p x u) (yv : val p y v) :
      meet R j x y ↔ meet P j u v := by
    constructor
    · intro h i hi
      have ia := subOfLe oa ja i hi
      exact (ep i u v ia).mpr ⟨(typed q.1 xu).2,(typed q.1 yv).2,
        (labelLiftExact A q ia xu yv).mpr ((er i x y ia).mp (h i hi)).2.2⟩
    · intro h i hi
      have ia := subOfLe oa ja i hi
      exact (er i x y ia).mpr ⟨(typed q.1 xu).1,(typed q.1 yv).1,
        (labelLiftExact A q ia xu yv).mp ((ep i u v ia).mp (h i hi)).2.2⟩
  refine ⟨R,P,rR,pP,er,ep,read,?_⟩
  intro u v hu hv
  obtain ⟨x,xu⟩ := q.2.1 u hu
  obtain ⟨y,yv⟩ := q.2.1 v hv
  have raw : meet R a x y ↔ TopAgreement F a x y := by
    exact ⟨fun h i hi => ((er i x y hi).mp (h i hi)).2.2,
      fun h i hi => (er i x y hi).mpr ⟨(typed q.1 xu).1,(typed q.1 yv).1,h i hi⟩⟩
  exact (read a (.inr rfl) x y u v xu yv).symm.trans (raw.trans
    ((q.2.2 x y (typed q.1 xu).1 (typed q.1 yv).1).symm.trans (kerEq q.1 xu yv)))


/-- Exactly the prefix algebra fields, excluding the geometric forward
interval theorem. Neither the theorem nor its lower witness is presumed. -/
structure PrefixBase (Q a P : V) : Prop where
  family : fam P (el a)
  refl : ∀ i, i ∈ a → ∀ x, row Q a x → rel P i x x
  symm : ∀ i, i ∈ a → ∀ x y, rel P i x y → rel P i y x
  trans : ∀ i, i ∈ a → ∀ x y z, rel P i x y → rel P i y z → rel P i x z
  top : ∀ x y, row Q a x → row Q a y → meet P a x y → x = y

/-- New actual nominal consumer for the proper addressed carrier, when its
Borel basis and same-rank label evaluator have been constructed. -/
theorem prefixPresentation (H : ZF V) {w X B D a F Q p : V}
    (oa : ord a) (A : RankLabels X a F) (q : LabelQuotient X D a F p)
    (b : Basic w X B) (hD : ∀ u, u ∈ D ↔ row Q a u) :
    ∃ R P, Presentation w X B R a Q P p ∧ PrefixBase Q a P ∧
      ∀ j, le j a → ∀ x y, x ∈ X → y ∈ X →
        (meet R j x y ↔ ∀ i, i ∈ j → LabelAgree F i x y) := by
  obtain ⟨R,P,rR,rP,eR,eP,read,top⟩ := prefixReadout H oa A q
  have typ : el D = row Q a := funext fun u => propext (hD u)
  refine ⟨R,P,⟨b,rR,typ ▸ q.1,typ ▸ q.2.1,read⟩,⟨rP,?_,?_,?_,?_⟩,?_⟩
  · intro i hi x hx
    have xd := (hD x).mpr hx
    obtain ⟨y,yx⟩ := q.2.1 x xd
    exact (eP i x x hi).mpr ⟨xd,xd,y,y,yx,yx,labelRefl A hi (typed q.1 yx).1⟩
  · intro i hi x y h
    obtain ⟨hx,hy,u,v,ux,vy,k⟩ := (eP i x y hi).mp h
    exact (eP i y x hi).mpr ⟨hy,hx,v,u,vy,ux,labelSymm k⟩
  · intro i hi x y z l m
    obtain ⟨hx,hy,u,v,ux,vy,k⟩ := (eP i x y hi).mp l
    obtain ⟨_,hz,v',w',v'y,wz,k'⟩ := (eP i y z hi).mp m
    have middle := (q.2.2 v v' (typed q.1 vy).1 (typed q.1 v'y).1).mp ⟨y,vy,v'y⟩ i hi
    exact (eP i x z hi).mpr ⟨hx,hz,u,w',ux,wz,labelTrans A k (labelTrans A middle k')⟩
  · intro x y hx hy h
    exact (top x y ((hD x).mpr hx) ((hD y).mpr hy)).mp h
  · intro j ja x y hx hy
    exact ⟨fun h i hi => ((eR i x y (subOfLe oa ja i hi)).mp (h i hi)).2.2,
      fun h i hi => (eR i x y (subOfLe oa ja i hi)).mpr ⟨hx,hy,h i hi⟩⟩

theorem PrefixBase.withForward {Q a P : V} (G : PrefixBase Q a P)
    (h : ∀ u v d, ord u → ord v → sub u a → sub v a → ¬ sub v u → tail u v d →
      ∀ A, cls (row Q a) (meet P u) A → emb (cls (el A) (meet P v)) (row Q d)) :
    PrefixGeometry Q a P := ⟨G.family,G.refl,G.symm,G.trans,G.top,h⟩

end IU4102.Native
