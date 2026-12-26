import IUFixedEvents
import IUFixedMove
import IUPullback

/-!
# Bounded Separation in the valuation extension

All auxiliary tables come from the same fixed finite list. In particular
the induction on the test adds no schema to the hypotheses on the ground.
-/

set_option autoImplicit false
noncomputable section
namespace IU1082.Conventional
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

namespace Tables

variable {M D U : Z} (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ tableSentences, s.Realize M []) (hD : D ∈ M)
    {G : Set P.Conditions} (hG : Generic P G)

def Fields (G : Set P.Conditions) (D : Z) (v : Z → List Z) : Prop :=
  ∀ k : ℕ, ∃ f, Column M D f ∧ ∀ i ∈ D, val P G (f i) = (v i).getD k ∅

include P hM h hD
theorem extendFields {v : Z → List Z} (hv : Fields P G D v) (hU : U ∈ M) :
    Fields P G (prod D U) (fun z => val P G (snd z) :: v (fst z)) := by
  intro k
  cases k with
  | zero => exact ⟨snd,last P hM h hD hU,fun _ _ => rfl⟩
  | succ k =>
    obtain ⟨f,hf,e⟩ := hv k
    refine ⟨_,extend P hM h hD hU hf,?_⟩
    intro z hz
    obtain ⟨i,hi,j,_,rfl⟩ := mem_prod.mp hz
    change val P G (f (fst (pair i j))) = (v (fst (pair i j))).getD k ∅
    rw [fst_pair]
    exact e i hi

include hG
theorem termFields {v : Z → List Z} (hv : Fields P G D v) (t : Term) :
    ∃ f, Column M D f ∧ ∀ i ∈ D, val P G (f i) = t.eval (v i) := by
  induction t with
  | var k => exact hv k
  | pair a b ia ib =>
    obtain ⟨f,hf,ef⟩ := ia
    obtain ⟨g,hg,eg⟩ := ib
    refine ⟨_,buildPair P hM h hD hf hg,fun i hi => ?_⟩
    exact (NameSchema.val_ord P hG.nonempty _ _).trans (congrArg₂ pair (ef i hi) (eg i hi))

variable {u w : Z → Prop}

theorem lor (hu : Occurs P G D u) (hw : Occurs P G D w) :
    Occurs P G D (fun i => u i ∨ w i) :=
  changeEvent P (neg P hM h hD hG (conj P hM h hG (neg P hM h hD hG hu)
    (neg P hM h hD hG hw))) (fun _ _ => by tauto)

theorem arr (hu : Occurs P G D u) (hw : Occurs P G D w) :
    Occurs P G D (fun i => u i → w i) :=
  changeEvent P (lor P hM h hD hG (neg P hM h hD hG hu) hw) (fun _ _ => by tauto)

theorem boundedEvents (φ : Formula) (hb : isBounded φ) {v : Z → List Z}
    (hv : Fields P G D v) : Occurs P G D (fun i => φ.eval (extension P G) (v i)) := by
  induction φ generalizing D v with
  | eq a b =>
    obtain ⟨f,hf,ef⟩ := termFields P hM h hD hG hv a
    obtain ⟨g,hg,eg⟩ := termFields P hM h hD hG hv b
    exact changeEvent P (equal P hM h hD hG hf hg)
      (fun i hi => by simp only [ef i hi,eg i hi,Formula.eval])
  | mem a b =>
    obtain ⟨f,hf,ef⟩ := termFields P hM h hD hG hv a
    obtain ⟨g,hg,eg⟩ := termFields P hM h hD hG hv b
    exact changeEvent P (member P hM h hD hG hf hg)
      (fun i hi => by simp only [ef i hi,eg i hi,Formula.eval])
  | conj a b ia ib =>
    obtain ⟨ha,hb'⟩ := Bool.and_eq_true_iff.mp hb
    exact conj P hM h hG (ia hD ha hv) (ib hD hb' hv)
  | disj a b ia ib =>
    obtain ⟨ha,hb'⟩ := Bool.and_eq_true_iff.mp hb
    exact lor P hM h hD hG (ia hD ha hv) (ib hD hb' hv)
  | imp a b ia ib =>
    obtain ⟨ha,hb'⟩ := Bool.and_eq_true_iff.mp hb
    exact arr P hM h hD hG (ia hD ha hv) (ib hD hb' hv)
  | iff a b ia ib =>
    obtain ⟨ha,hb'⟩ := Bool.and_eq_true_iff.mp hb
    have l := ia hD ha hv
    have r := ib hD hb' hv
    exact changeEvent P (conj P hM h hG (arr P hM h hD hG l r) (arr P hM h hD hG r l))
      (fun _ _ => by simp only [Formula.eval,iff_iff_implies_and_implies])
  | neg a ia => exact neg P hM h hD hG (ia hD hb hv)
  | ex | all => cases hb
  | bex t a ia =>
    obtain ⟨f,hf,ef⟩ := termFields P hM h hD hG hv t
    refine changeEvent P (project P hM h hD hG hf
      (fun i x => a.eval (extension P G) (x :: v i)) ?_) ?_
    · intro U hU
      exact ia ((hM.checkFragment P).prod hD hU) hb (extendFields P hM h hD hv hU)
    · intro i hi
      simp only [ef i hi,Formula.eval]
  | ball t a ia =>
    obtain ⟨f,hf,ef⟩ := termFields P hM h hD hG hv t
    refine changeEvent P (neg P hM h hD hG (project P hM h hD hG hf
      (fun i x => ¬ a.eval (extension P G) (x :: v i)) ?_)) ?_
    · intro U hU
      have hd := (hM.checkFragment P).prod hD hU
      exact neg P hM h hd hG (ia hd hb (extendFields P hM h hD hv hU))
    · intro i hi
      simp only [ef i hi,Formula.eval,not_exists,not_and,not_not]

omit hD in
theorem separation (hempty : (∅ : ZFSet) ∈ M)
    (hp : ∀ s ∈ powerSentences, s.Realize M [])
    (φ : Formula) (hb : isBounded φ) (v : List Z) (hv : ∀ y ∈ v, y ∈ extension P G)
    {X : Z} (hX : X ∈ extension P G) :
    ZFSet.sep (fun x => φ.eval (extension P G) (x :: v)) X ∈ extension P G := by
  obtain ⟨a,ha,na,rfl⟩ := (mem_extension P G _).mp hX
  have B := hM.checkFragment P
  have hem := ground_subset_extension P B hG hempty
  have hd := B.sUnion (B.sUnion ha)
  have fs : Fields P G (fiber a) (fun i => val P G i :: v) := by
    intro k
    cases k with
    | zero => exact ⟨_,diagonal P hM h hd,fun _ _ => rfl⟩
    | succ k =>
      have hm : v.getD k ∅ ∈ extension P G := by
        rw [List.getD_eq_getElem?_getD]
        cases he : v[k]? with
        | none => exact hem
        | some y => exact hv y (List.mem_of_getElem? he)
      obtain ⟨t,ht,_,et⟩ := (mem_extension P G _).mp hm
      exact ⟨_,constant P hM hd ht,fun _ _ => et.symm⟩
  obtain ⟨F,hF,eF⟩ := boundedEvents P hM h hd hG φ hb fs
  obtain ⟨d,hdd,bd⟩ := Power.below_exists P hM hp ha
  have hsub : d ∩ F ⊆ d := fun {_} hz => (mem_inter.mp hz).1
  refine (mem_extension P G _).mpr ⟨_,inter P hM h hdd hF,
    Power.Below.subname P bd na hsub,?_⟩
  apply ZFSet.ext
  intro z
  rw [mem_sep]
  constructor
  · rintro ⟨hz,ht⟩
    obtain ⟨x,p,hx,hp',rfl⟩ := (mem_val P G _ _).mp hz
    have ex := eF x (child_bound hx)
    obtain ⟨q,hq,hq'⟩ := ex.2.mp ht
    obtain ⟨r,hr,hrp,hrq⟩ := hG.directed hp' hq
    exact (mem_val P G _ _).mpr ⟨x,r,mem_inter.mpr
      ⟨(bd _).mpr ⟨x,r,p,rfl,hx,hrp⟩,ex.1 q r hq' hrq⟩,hr,rfl⟩
  · intro hz
    have sub := Power.Below.subvalue P hG bd hsub hz
    refine ⟨sub,?_⟩
    obtain ⟨x,p,hx,hp',rfl⟩ := (mem_val P G _ _).mp hz
    obtain ⟨y,r,q,he,hy,_⟩ := (bd _).mp (mem_inter.mp hx).1
    obtain ⟨rfl,_⟩ := pair_inj.mp he
    exact (eF _ (child_bound hy)).2.mpr ⟨p,hp',(mem_inter.mp hx).2⟩

end Tables
open Tables

variable {M : Z} (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ tableSentences, s.Realize M [])
    (hw : ZFSet.omega ∈ M) {G : Set P.Conditions} (hG : Generic P G)

include hM h in
theorem extension_val (G : Set P.Conditions) (hm : ∀ s ∈ moveSentences, s.Realize M []) :
    ∀ t ∈ M, val P G t ∈ extension P G := by
  have B := hM.checkFragment P
  have idtag : tagGraph P id ∈ M := by
    obtain ⟨F,hF,eF⟩ := diagonal P hM h P.carrier_mem
    have hprod := B.prod P.carrier_mem P.carrier_mem
    have eq : F ∩ prod P.carrier P.carrier = tagGraph P id := by
      apply ZFSet.ext
      intro z
      rw [tagGraph,mem_range,mem_inter]
      constructor
      · rintro ⟨hf,hz⟩
        obtain ⟨p,hp,q,_,rfl⟩ := mem_prod.mp hz
        have he := (eF p hp q).mp hf
        exact ⟨⟨p,hp⟩,congrArg (pair p) he.symm⟩
      · rintro ⟨p,rfl⟩
        exact ⟨(eF _ p.property _).mpr rfl,pair_mem_prod.mpr ⟨p.property,p.property⟩⟩
    rw [← eq]
    exact inter P hM h hF hprod
  intro t ht
  exact (mem_extension P G _).mpr ⟨_,moveName_mem P id (move_of_sentences P hM hm) idtag ht,
    moveName_hereditary P id t, (val_moveName P id (G := G) (H := G) (fun _ => Iff.rfl) t).symm⟩

include hM h hG in
theorem extension_cover (hm : ∀ s ∈ moveSentences, s.Realize M []) :
    ∀ a ∈ extension P G, ∃ d ∈ extension P G, a ∈ d ∧ d.IsTransitive := by
  have B := hM.checkFragment P
  intro a ha
  obtain ⟨t,ht,_,rfl⟩ := (mem_extension P G a).mp ha
  obtain ⟨D,hD,htD,hd⟩ := transitiveCover P B ht
  let r := prod D P.carrier
  have hr := B.prod hD P.carrier_mem
  have hr' : val P G r ∈ extension P G :=
    extension_val P hM h G hm r hr
  obtain ⟨q,hq⟩ := hG.nonempty
  have hit (x : Z) (hx : x ∈ D) : val P G x ∈ val P G r :=
    (mem_val P G _ _).mpr ⟨x,q,pair_mem_prod.mpr ⟨hx,q.property⟩,hq,rfl⟩
  refine ⟨_,hr',hit t htD,?_⟩
  intro x hx y hy
  obtain ⟨s,_,hs,_,rfl⟩ := (mem_val P G _ _).mp hx
  obtain ⟨u,p,hu,_,rfl⟩ := (mem_val P G _ _).mp hy
  exact hit u (hd _ (hd _ (hd _ (pair_mem_prod.mp hs).1 _ hu) _ (mem_insert _ _))
    _ (mem_singleton.mpr rfl))

include hM h hG hw in
theorem extension_bounded (hn : ∀ s ∈ nameSentences, s.Realize M [])
    (hp : ∀ s ∈ powerSentences, s.Realize M []) : BoundedOps (extension P G) where
  toGroundBase := extension_base P hM hn hG
  transitive := fun _ hx _ hy => extension_transitive P G hx hy
  infinity := ground_subset_extension P (hM.checkFragment P) hG hw
  power := extension_power P hM hp hG
  sep := fun φ hb v hv _ hx => separation P hM h hG (P.down hw omega_zero) hp φ hb v hv hx

end IU1082.Conventional
