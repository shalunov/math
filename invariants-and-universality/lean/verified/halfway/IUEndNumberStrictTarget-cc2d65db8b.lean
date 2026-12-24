import IUEndUniversalPrintedCorollary
import IUPrintedMarkedTableBooleanCodeSemanticsExact

open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.Interval.BankSharpness
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.MarkedTable
noncomputable section
universe u

def endNumberFirstBlock (a : Ordinal.{u}) : Ordinal.{u} :=
  sInf {s : Ordinal.{u} | Chapter1.tail a s<a}

/-- First drop of the tail: it is a positive limit at every infinite
height. Nothing about an arbitrary normal-form enumeration is needed. -/
theorem endNumber_first_block_properties {a : Ordinal.{u}} (inf : ω≤a) :
    let ell := endNumberFirstBlock a
    ell≤a ∧ IsSuccLimit ell ∧ Chapter1.tail a ell<a ∧
      ∀ s<ell,Chapter1.tail a s=a := by
  let ell := endNumberFirstBlock a
  let V : Set Ordinal.{u} := {s | Chapter1.tail a s<a}
  have ha : 0<a := Ordinal.omega0_pos.trans_le inf
  have mem : a∈V := by simpa only [V,mem_ofPred_eq,Chapter1.tail,Ordinal.sub_self] using ha
  have la : ell≤a := csInf_le (OrderBot.bddBelow _) mem
  have lm : Chapter1.tail a ell<a := csInf_mem (show V.Nonempty from ⟨a,mem⟩)
  have eq (s : Ordinal.{u}) (hs : s<ell) : Chapter1.tail a s=a := by
    apply le_antisymm (Ordinal.sub_le_self _ _)
    by_contra! h
    exact hs.not_ge (csInf_le (OrderBot.bddBelow _) (show s∈V from h))
  have l0 : ell≠0 := by
    intro z
    rw [z,Chapter1.tail,Ordinal.sub_zero] at lm
    exact (lt_irrefl _ lm)
  have lim : IsSuccLimit ell := by
    refine Ordinal.isSuccLimit_iff.2 ⟨l0,Order.isSuccPrelimit_iff_succ_ne.2 fun s hs=>?_⟩
    have lt : s<ell := hs ▸ Order.lt_succ s
    have sa : s≤a := lt.le.trans la
    have base : s+a=a := by
      have he := Ordinal.add_sub_cancel_of_le sa
      rwa [show a-s=a from eq s lt] at he
    have add : ell+a=a := by rw [← hs,Order.succ_eq_add_one,add_assoc,Ordinal.one_add_of_omega0_le inf,base]
    have ee : Chapter1.tail a ell=a := add_left_cancel ((Ordinal.add_sub_cancel_of_le la).trans add.symm)
    exact lm.not_ge ee.ge
  exact ⟨la,lim,lm,eq⟩

abbrev EndNumberStrictSum (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) :=
  Σ n : ℕ,(FS L (r n)).carrier

def endNumberStrictSumRead (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) (n : ℕ)
    (z : EndNumberStrictSum L r) : (FS L (r n)).carrier :=
  if h : z.1=n then h ▸ z.2 else (FS L (r n)).point

theorem endNumberStrictSumRead_mk (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) (n : ℕ)
    (x : (FS L (r n)).carrier) :
    endNumberStrictSumRead L r n ⟨n,x⟩=x := by
  simp [endNumberStrictSumRead]

theorem endNumber_strictSum_measurableTag (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) :
    Measurable (fun z : EndNumberStrictSum L r=>z.1) :=
  (measurable_countable_sigma_iff _).2 (fun _=>measurable_const)

theorem endNumber_strictSum_readMeasurable (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) (n : ℕ) :
    Measurable (endNumberStrictSumRead L r n) := by
  apply (measurable_countable_sigma_iff _).2
  intro m
  by_cases h : m=n
  · subst m
    simp only [endNumberStrictSumRead_mk]
    exact measurable_id
  · simpa only [endNumberStrictSumRead,Sigma.fst,dite_eq_right h] using
      (measurable_const : Measurable (fun _ : (FS L (r m)).carrier=>(FS L (r n)).point))

def endNumberStrictSumRel (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u})
    (x y : EndNumberStrictSum L r) : Prop :=
  ∃ n,x.1=n ∧ y.1=n ∧ (FS L (r n)).rel
    (endNumberStrictSumRead L r n x) (endNumberStrictSumRead L r n y)

theorem endNumber_strictSum_equivalence (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) :
    Equivalence (endNumberStrictSumRel L r) := by
  refine ⟨fun x=>⟨x.1,rfl,rfl,(FS L (r x.1)).equiv.refl _⟩,?_,?_⟩
  · rintro x y ⟨n,hx,hy,h⟩
    exact ⟨n,hy,hx,(FS L (r n)).equiv.symm h⟩
  · rintro x y z ⟨n,hx,hy,h⟩ ⟨m,hy',hz,h'⟩
    have e : m=n := hy'.symm.trans hy
    rw [e] at hz h'
    exact ⟨n,hx,hz,(FS L (r n)).equiv.trans h h'⟩

theorem endNumber_strictSum_Borel (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) :
    MeasurableSet {p : EndNumberStrictSum L r × EndNumberStrictSum L r |
      endNumberStrictSumRel L r p.1 p.2} := by
  apply measurableSet_setOfPred.2
  have tag := endNumber_strictSum_measurableTag L r
  exact Measurable.exists fun n : ℕ=>
    ((tag.comp measurable_fst).eq measurable_const).and
      (((tag.comp measurable_snd).eq measurable_const).and
        (measurableSet_setOfPred.1 ((((endNumber_strictSum_readMeasurable L r n).comp measurable_fst).prodMk
         ((endNumber_strictSum_readMeasurable L r n).comp measurable_snd)) (fsBorel L (r n)))))

theorem endNumber_strictSum_standardBorel (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) :
    StandardBorelSpace (EndNumberStrictSum L r) := by
  let _ : ∀ n, StandardBorelSpace (FS L (r n)).carrier := fun n=>fsStandard L (r n)
  exact standardBorel_countable_sigma

/-- One literal strict Borel target for each countable limit: a disjoint
sum of a cofinal bank of lower jumps. Homogenizing just its smooth tag
on a full copy proves its exact allowed-length interval. -/
theorem endNumber_strictSum_allowed
    {a ell : Ordinal.{u}} (hc : Countable (Iio a)) (hell : ell≤a) (pell : 0<ell)
    (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell)
    (cof : ∀ b<ell,∃ n,b≤r n) (b : Ordinal.{u}) :
    (b≤a ∧ Chapter1.Reduces (IntervalCode L b).rel (endNumberStrictSumRel L r)) ↔ b<ell := by
  let Y := EndNumberStrictSum L r
  let R := endNumberStrictSumRel L r
  let tag : Y→ℕ := fun x=>x.1
  have mtag := endNumber_strictSum_measurableTag L r
  have hcell : Countable (Iio ell) := countableOrdinalDown hc hell
  let M := instantiatedPrintedIntervalTheorem ell hcell
  constructor
  · rintro ⟨hb,red⟩
    by_contra! h
    have bpos : 0<b := pell.trans_le h
    rw [IntervalCode,ite_eq_right bpos.ne'] at red
    have mono : Chapter1.Reduces (FS L ell).rel (FS L b).rel := fsMono L b (countableOrdinalDown hc hb) ell h
    obtain ⟨f,mf,rf⟩ := mono.trans red
    let F : Setoid (FS L ell).carrier := ⟨(FS L ell).rel,(FS L ell).equiv⟩
    let code := endUniversal_numberAtom ∘ tag ∘ f
    have mc : Measurable code := ((measurable_of_countable endUniversal_numberAtom).comp mtag).comp mf
    have H : Chapter1.Reduces (FS M.L ell).rel F.r ∧ Chapter1.Reduces F.r (FS M.L ell).rel :=
      ⟨fsChangeLadders M.L L ell hcell,fsChangeLadders L M.L ell hcell⟩
    have inv (x y : (FS L ell).carrier) (hxy : F.r x y) : code x=code y := by
      obtain ⟨n,hx,hy,_⟩ := (rf x y).1 hxy
      exact congrArg endUniversal_numberAtom (hx.trans hy.symm)
    obtain ⟨center,g,mg,rg⟩ := printed_profile_full_fiber hcell pell M F H code mc inv
    let n := tag (f center)
    have tags (x : (FS L ell).carrier) : tag (f (g x).val)=n :=
      endUniversal_numberAtom_injective (g x).property
    have lower : Chapter1.Reduces (FS L ell).rel (FS L (r n)).rel := by
      refine ⟨fun x=>endNumberStrictSumRead L r n (f (g x).val),?_,?_⟩
      · exact (endNumber_strictSum_readMeasurable L r n).comp (mf.comp (measurable_subtype_coe.comp mg))
      · intro x y
        refine ((rg x y).trans (rf _ _)).trans ⟨?_,fun hh=>⟨n,tags x,tags y,hh⟩⟩
        rintro ⟨k,hx,_,hrel⟩
        have kn : k=n := hx.symm.trans (tags x)
        rw [kn] at hrel
        exact hrel
    exact InvariantsUniversality.Chapter4.VirtualBaire.fs_strict_of_lt L hcell (hr n) lower
  · intro hb
    refine ⟨hb.le.trans hell,?_⟩
    by_cases zero : b=0
    · rw [IntervalCode,ite_eq_left zero]
      let p : Y := ⟨0,(FS L (r 0)).point⟩
      exact ⟨fun _=>p,measurable_const,fun _ _=>⟨fun _=>(endNumber_strictSum_equivalence L r).refl _,fun _=>trivial⟩⟩
    · obtain ⟨n,hn⟩ := cof b hb
      rw [IntervalCode,ite_eq_right zero]
      have into : Chapter1.Reduces (FS L (r n)).rel R := by
        let g (x : (FS L (r n)).carrier) : Y := ⟨n,x⟩
        have mg : Measurable g := (measurable_countable_sigma_iff (id : Y→Y)).1 measurable_id n
        refine ⟨g,mg,fun x y=>⟨?_,?_⟩⟩
        · intro h
          exact ⟨n,rfl,rfl,by simpa only [g,endNumberStrictSumRead_mk] using h⟩
        · rintro ⟨k,hk,_,h⟩
          have eq : n=k := hk
          subst k
          simpa only [g,endNumberStrictSumRead_mk] using h
      have mono : Chapter1.Reduces (FS L b).rel (FS L (r n)).rel :=
        fsMono L (r n) (countableOrdinalDown hc ((hr n).le.trans hell)) b hn
      exact mono.trans into

#print axioms endNumber_first_block_properties
#print axioms endNumber_strictSum_Borel
#print axioms endNumber_strictSum_allowed
end
end InvariantsUniversality.Chapter18
