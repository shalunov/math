import Qual922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open IU923.Law (truth matrix matrix_mono matrix_ar projection_iff)
open IU923 (natTag pairB)
open JPCube.Effective (Ar Fn RealVar)
open Encodable (encode)
open scoped ENNReal

def LawIndex (l : ℕ) (μ : Measure X) :=
  IsProbabilityMeasure μ ∧ Valid l ∧ ∀ k : K, Holds l (probe (encode k)) ↔ Brief922.cut μ k

theorem taggedEval (b : Bool) : IU923.proj (natTag id)
    (fun p => ∃ z, Witness p.2 p.1 b z) := by
  have h : Primrec (fun a : S × S => pair (right (a.1.getD 0 0)) b.toNat) :=
    Primrec₂.natPair.comp (pr.comp ((Primrec.list_getD 0).comp Primrec.fst (Primrec.const 0)))
      (Primrec.const b.toNat)
  have g : Primrec (fun a : S × S => a.1.map left) :=
    Primrec.list_map Primrec.fst (Primrec₂.mk (pl.comp Primrec.snd))
  apply prefix_proj (Primrec.eq.comp (root_pr.comp (spool_pr h g Primrec.snd))
    (Primrec.const true)).computablePred
  intro p
  refine exists_congr fun z => (root_prefix _ _ _ _).trans (forall_congr' fun n => ?_)
  cases n with
  | zero => rfl
  | succ n =>
    have a : left ∘ natTag id p = p.1 := by funext i; simp [natTag,pairB,left]
    have d : right (natTag id p 0) = p.2 := by simp [natTag,pairB,right]
    have m : (pref (natTag id p) (n+1)).map left = pref p.1 (n+1) := by simp [pref,a]
    simp only [get _ (Nat.succ_pos n),d,m,spool_eq]
    rfl

def yesCut (a : ℕ × K) := ∃ z, Witness a.1 (probe (encode a.2)) true z

theorem yesProj : IU923.proj (fun a : ℕ × K => probe (encode a)) yesCut := by
  exact ((taggedEval true).comp (fun a : ℕ × K => (probe (encode a.2),a.1))).recode
    (.pair .snd .fst) (by rintro ⟨l,k⟩ i; simp [natTag,pairB,probe,Encodable.encode_prod_val])

theorem zip_cont (x : X) : Continuous (zip x) :=
  continuous_pi fun i => (continuous_of_discreteTopology (f := pair (x i))).comp
    (continuous_apply i)

theorem zip_cyl (x : X) (s : S) :
    zip x ⁻¹' IU923.cyl s = {y | pref x s.length = s.map left ∧ y ∈ IU923.cyl (s.map right)} := by
  ext y
  simp only [Set.mem_preimage,IU923.cyl,Set.mem_ofPred_eq,pref_word]
  constructor
  · intro h
    have e (i : Fin s.length) := congrArg Nat.unpair (h i)
    simp only [zip,unpair_pair] at e
    constructor
    · apply List.ext_getElem (by simp)
      intro i hi _
      have l : i < s.length := by simpa using hi
      simpa [left] using congrArg Prod.fst (e ⟨i,l⟩)
    intro i
    simpa [right] using congrArg Prod.snd (e ⟨i,by simpa using i.isLt⟩)
  rintro ⟨h,g⟩ i
  have a := congrArg (fun v : S => v.getD i.val 0) h
  have d := g ⟨i.val,by simp⟩
  simp [List.getD_eq_getElem?_getD,i.isLt,left,right] at a d
  simp [zip,a,d]

theorem zip_truth (x : X) (μ : Measure X) (k : K) :
    IU923.Law.truth (μ.map (zip x)) k ↔
      pref x k.1.length = k.1.map left ∧ Brief922.cut μ (k.1.map right,k.2) := by
  unfold IU923.Law.truth
  rw [Measure.map_apply (zip_cont x).measurable (IU923.Law.cyl_measurable _),zip_cyl]
  by_cases h : pref x k.1.length = k.1.map left
  · simp only [h,true_and,IU922.cyl_eq]
    rfl
  simp [h]

noncomputable def input (a : RealVar) := IU923.tape 0 (slice a 1)
def args (z : X) : (X × ℕ) × ℕ :=
  ((left ∘ left ∘ z,right (left (z 0))),right (z 0))

theorem args_tag (p : (X × ℕ) × ℕ) : args (natTag (natTag id) p) = p := by
  simp [args,natTag,pairB,Function.comp_def,left,right]

theorem input_fn : Fn input :=
  (ar_slice (IU923.tape_fn 0).graph).sub ((Computable.const 1).pair Computable.id)

theorem combine (b z : X) (s : RealVar) :
    ∃ a, IU923.tape 0 a = b ∧ input a = z ∧ slice a 0 = s := by
  obtain ⟨u,hu⟩ := IU923.tape_surj (fun _ => b)
  obtain ⟨v,hv⟩ := IU923.tape_surj (fun _ => z)
  let a : RealVar := fun j => if j.unpair.1 = 1 then s j.unpair.2 else
    if j.unpair.1 = 2 then v j.unpair.2 else u j
  refine ⟨a,?_,?_,?_⟩
  · refine Eq.trans ?_ (hu 0)
    funext i
    simp [IU923.tape,a,Encodable.encode_prod_val]
  · have e : slice a 1 = v := by funext j; simp [a,slice]
    rw [input,e,hv]
  funext j
  simp [a,slice]

abbrev Triple := (X × ℕ) × ℕ

def tag3 := natTag (natTag (id : X → X))

def scanCut (O : RealVar → ℕ × K → Prop) (s : RealVar) (p : Triple) (k : K) :=
  pref (numeric p.1.1) k.1.length = k.1.map left ∧
  O s (right p.1.2,k.1.map right,k.2)

def entry (p : Triple) := (left p.1.2,p.2,p.2)

def sufficient (t : IU923.PR) (O : RealVar → ℕ × K → Prop) (p : Triple) :=
  ∃ s b, matrix t (scanCut O s p) b (entry p)

open Computable in
theorem arithmetic_mass {O : RealVar → ℕ × K → Prop} (h : Ar O) (t : IU923.PR) :
    Ar (fun a (_ : ℕ) => matrix t (scanCut O (slice a 0) (args (input a)))
      (IU923.tape 0 a) (entry (args (input a)))) := by
  have x : Fn (fun a => numeric (args (input a)).1.1) :=
    (((input_fn.map pl.to_comp).map pl.to_comp).map
      (Primrec.beq.comp Primrec.id (Primrec.const 1)).to_comp).map
        (Primrec.dom_bool Bool.toNat).to_comp
  have i : Fn (fun a (_ : ℕ) => (args (input a)).1.2) :=
    ((input_fn.sub (const 0)).map pl.to_comp).map pr.to_comp
  have j : Fn (fun a (_ : ℕ) => (args (input a)).2) :=
    (input_fn.sub (const 0)).map pr.to_comp
  have q : Ar (fun a => scanCut O (slice a 0) (args (input a))) := by
    have m {f : ℕ → ℕ} (hf : Primrec f) : Computable (fun k : K => k.1.map f) :=
      (Primrec.list_map Primrec.fst (Primrec₂.mk (hf.comp Primrec.snd))).to_comp
    unfold scanCut
    simp only [pref_word]
    exact (((IU923.word_fn x).sub (list_length.comp fst)).eq (.lift (m pl))).conj
      (((Fn.lift (const 0)).pair ((((i.sub (const 0)).map pr.to_comp)).pair
        (Fn.lift ((m pr).pair snd)))).subst (ar_slice h))
  exact ((i.map pl.to_comp).pair (j.pair j)).subst (matrix_ar t q)

theorem mass_proj {O : RealVar → ℕ × K → Prop} (h : Ar O) (t : IU923.PR) :
    IU923.proj tag3 (sufficient t O) := by
  refine ((IU923.proj_of_ar (arithmetic_mass h t) input_fn).comp tag3).congr (fun p => ?_)
  constructor
  · rintro ⟨a,ha,e⟩
    rw [e,tag3,args_tag] at ha
    exact ⟨_,_,ha⟩
  rintro ⟨s,b,hb⟩
  obtain ⟨a,e,f,g⟩ := combine b (tag3 p) s
  refine ⟨a,?_,f⟩
  rw [e,f,g,tag3,args_tag]
  exact hb

def negSection (v : X × ℕ) := ∃ z, Witness v.2 v.1 false z

theorem neg_meas {e : ℕ} (he : Valid e) :
    MeasurableSet {u | negSection (u,e)} := by
  have h : IU923.light (natTag id) (fun p : X × ℕ => ¬Holds e p.1) := by
    have pol (b : Bool) : IU923.proj (natTag id)
        (fun p : X × ℕ => ∃ z, Witness e p.1 b z) := by
      obtain ⟨c,hc⟩ := IU923.PR.of_natPrimrec (Primrec.nat_iff.mp (Primrec.const e))
      exact ((taggedEval b).comp (fun p : X × ℕ => (p.1,e))).recode
        (.pair .fst c) (by intros; simp [natTag,pairB,hc])
    exact ⟨(pol false).congr (fun p => (negative he _).symm),
      (pol true).congr (fun p => (positive he _).symm.trans not_not.symm)⟩
  simpa only [negSection,negative he] using IU923.tag_measurable h 0

theorem mass_spec {O : RealVar → ℕ × K → Prop}
    (hs : ∀ s a, O s a → yesCut a) (hc : ∃ s, ∀ a, yesCut a → O s a)
    {t : IU923.PR} (ht : ∀ v, negSection v ↔ ∃ w, IU923.accepts t
      (IU923.Law.tagged v.2) v.1 w)
    {μ : Measure X} {e l : ℕ} (he : Valid e) (hl : LawIndex l μ) (x : X) (n : ℕ) :
    sufficient t O ((x,pair e l),n) ↔
    IU923.Law.val (n,n) < μ (Prod.mk (array x) ⁻¹' field e)ᶜ := by
  let : IsProbabilityMeasure μ := hl.1
  let ν := μ.map (zip (numeric x))
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (zip_cont _).measurable.aemeasurable).mpr hl.1
  let p : Triple := ((x,pair e l),n)
  have eq : ν {u | ∃ w, IU923.accepts t (IU923.Law.tagged e) u w} =
      μ (Prod.mk (array x) ⁻¹' field e)ᶜ := by
    have eq' : {u | ∃ w, IU923.accepts t (IU923.Law.tagged e) u w} =
        {u | negSection (u,e)} := Set.ext fun u => (ht (u,e)).symm
    rw [eq',Measure.map_apply (zip_cont _).measurable (neg_meas he)]
    congr 1
    ext y
    exact (negative he (zip (numeric x) y)).symm.trans (by rw [numeric_flat]; rfl)
  have co (k : K) : IU923.Law.truth ν k ↔ scanCut (fun _ => yesCut) (fun _ => False) p k := by
    simp only [ν,zip_truth,scanCut,p,right,unpair_pair,yesCut,← positive hl.2.1,hl.2.2]
  rw [← eq]
  have g := projection_iff ν t (e,n,n)
  change sufficient t O p ↔ IU923.Law.val (e,n,n).2 < _
  rw [g]
  have eqp : entry p = (e,n,n) := by simp [entry,p,left]
  constructor
  · rintro ⟨s,b,hb⟩
    rw [eqp] at hb
    exact ⟨b,matrix_mono hb (fun k hk => (co k).mpr ⟨hk.1,hs s _ hk.2⟩)⟩
  rintro ⟨b,hb⟩
  obtain ⟨s,h⟩ := hc
  refine ⟨s,b,?_⟩
  rw [eqp]
  exact matrix_mono hb (fun k hk => ⟨((co k).mp hk).1,h _ ((co k).mp hk).2⟩)

theorem bad_mass :
    ∃ B : X × ℕ → Prop, IU923.proj (natTag id) B ∧
      ∀ (μ : Measure X) (e l : ℕ), Valid e → LawIndex l μ →
      ∀ x, B (x,pair e l) ↔ ¬0 < μ (Prod.mk (array x) ⁻¹' field e) := by
  obtain ⟨t,ht⟩ := taggedEval false
  obtain ⟨O,ho,hs,hc⟩ := IU923.oracle_of_proj yesProj
  obtain ⟨s,_,h⟩ := hc id
  refine ⟨_,IU923.proj.forall_nat (c := natTag id) (mass_proj ho t),?_⟩
  intro μ e l he hl x
  let : IsProbabilityMeasure μ := hl.1
  have hm : MeasurableSet (Prod.mk (array x) ⁻¹' field e) :=
    (IU923.field_measurable (P := fun w => Prod.mk w ⁻¹' field e)
      (field_light (field_light_of_valid he))).preimage (measurable_const.prodMk measurable_id)
  refine (forall_congr' fun n => mass_spec hs ⟨s,h⟩ (t := t) ht he hl x n).trans ?_
  exact IU923.complement_cuts hm

theorem proj_index {P : ℕ → Prop} (h : IU923.proj probe P) :
    ∃ t, coIndex {i | ¬P i} t := by
  obtain ⟨t,e⟩ := h
  have h₁ : Primrec (fun a : ℕ × S => pref (probe a.1) a.2.length) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
      (Primrec₂.mk (Primrec.fst.comp Primrec.fst))
  refine ⟨_,(Primrec.eq.comp ((Primrec.nat_iff.mpr t.run_nat_primrec).comp
    (Primrec₂.natPair.comp (Primrec.encode.comp h₁) (Primrec.encode.comp Primrec.snd)))
    (Primrec.const 0)).computablePred,fun i => ?_⟩
  simp only [Set.mem_ofPred_eq,not_not,len]
  simp only [pref_word]
  exact e i

theorem measure_code :
    ∃ R t, coIndex R t ∧ ∀ (μ : Measure X) (e l : ℕ), Valid e → LawIndex l μ →
      (pair e l ∈ R ↔ ∀ w, 0 < μ (Prod.mk w ⁻¹' field e)) := by
  obtain ⟨B,hb,g⟩ := bad_mass
  obtain ⟨t,ht⟩ := proj_index (IU923.proj.exists_real (c := probe) hb)
  refine ⟨_,t,ht,fun μ e l he hl => ?_⟩
  simp only [Set.mem_ofPred_eq,not_exists,g μ e l he hl,not_not]
  exact ⟨fun h w => by simpa only [array_flat] using h (flat w),fun h x => h (array x)⟩

theorem null_analytic {P : Set (W × X)} (hp : TypicalConstantSelection.LightfaceDelta11 P)
    {μ : Measure X} (hμ : eff μ) :
    analytic {w | ¬0 < μ (Prod.mk w ⁻¹' P)} := by
  obtain ⟨e,he,g⟩ := array_index hp
  have f : field e = P := Set.ext fun p => g p.1 p.2
  obtain ⟨l,hl,m⟩ := law_index hμ
  obtain ⟨B,hb,t⟩ := bad_mass
  obtain ⟨c,hc⟩ := IU923.PR.of_natPrimrec (Primrec.nat_iff.mp (Primrec.const (pair e l)))
  have d : IU923.proj id (fun x : X => B (x,pair e l)) :=
    (hb.comp (fun x : X => (x,pair e l))).recode (.pair .ident c)
      (by intros; simp [natTag,pairB,hc])
  obtain ⟨_,ht,a⟩ := IU923.Basis.to_projection (S := {x | B (x,pair e l)}) d
  refine ⟨_,ht,fun w => ?_⟩
  have s (x : X) (n : ℕ) : TypicalConstantSelection.pref x n = pref x n := rfl
  simpa only [Set.mem_ofPred_eq,s,t μ e l he ⟨hμ.1,hl,m⟩,array_flat,f] using a (flat w)

end IU922
