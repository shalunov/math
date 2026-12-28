import ArityTuples1636

/-! Labels are one internal graph on the product of the arity and
the address set. The target graph has no regularity hypotheses. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632 IU1633 IU1633.Names
open scoped Classical
variable {A J K : Type} [CompleteBooleanAlgebra A]

def Relabel {V : Ultra A} (I L t w : Obj V) :=
  ∀ i ∈ I, ∀ x y, Edge t i x → Edge w i y → Edge L (opair i x) y

def DecodesAt {V : Ultra A} (I X T G L t : Obj V) :=
  ∃ w ∈ X, Relabel I L t w ∧ ∀ z, Edge T t z → Edge G w z

def RepresentsAll {V : Ultra A} (I D X Y G : Obj V) :=
  ∀ T, Arr T Y (reals V) → ∃ L, Arr L (product I D) (reals V) ∧
    ∀ t ∈ Y, DecodesAt I X T G L t

def UniversalArity {V : Ultra A} (I D : Obj V) :=
  ∃ X Y G, FunctionSet X I (reals V) ∧ FunctionSet Y I D ∧
    TupleMap I X G ∧ RepresentsAll I D X Y G

namespace SectionName
variable {I D X Y T G L t w : ∀ V : Ultra A, Obj V}

theorem relabel (i : SectionName I) (l : SectionName L) (a : SectionName t) (b : SectionName w) :
    Local (fun V => Relabel (I V) (L V) (t V) (w V)) := by
  unfold Relabel
  exact Local.all fun j => ((raw j).belongs i).imp (Local.all fun x => Local.all fun y =>
    (a.edge (raw j) (raw x)).imp ((b.edge (raw j) (raw y)).imp
      (l.edge ((raw j).ordered (raw x)) (raw y))))

theorem decodes (i : SectionName I) (x : SectionName X) (a : SectionName T)
    (g : SectionName G) (l : SectionName L) (b : SectionName t) :
    Local (fun V => DecodesAt (I V) (X V) (T V) (G V) (L V) (t V)) := by
  unfold DecodesAt
  exact Local.ex fun r => ((raw r).belongs x).and ((i.relabel l b (raw r)).and
    (Local.all fun z => (a.edge b (raw z)).imp (g.edge (raw r) (raw z))))

theorem represents (i : SectionName I) (d : SectionName D)
    (x : SectionName X) (y : SectionName Y) (g : SectionName G) :
    Local (fun V => RepresentsAll (I V) (D V) (X V) (Y V) (G V)) := by
  unfold RepresentsAll
  exact Local.all fun a => ((raw a).arrow y re).imp (Local.ex fun l =>
    ((raw l).arrow (i.cart d) re).and (Local.all fun t => ((raw t).belongs y).imp
      (i.decodes x (raw a) g (raw l) (raw t))))

theorem universal_arity (i : SectionName I) (d : SectionName D) :
    Local (fun V => UniversalArity (I V) (D V)) := by
  unfold UniversalArity
  exact Local.ex fun x => Local.ex fun y => Local.ex fun g =>
    ((raw x).arrows i re).and (((raw y).arrows i d).and
      ((i.tuple_map (raw x) (raw g)).and (i.represents d (raw x) (raw y) (raw g))))
end SectionName

def labelName (r : J → Name A) (s : K → Name A) (g : J → K → RealName A) :=
  zipName (cross r s) (fun i => real (g i.1 i.2))

def inputName (r : J → Name A) (a : J → RealName A) := zipName r (real ∘ a)

variable {I D : Name A} {r : J → Name A} {s : K → Name A}

theorem real_zip (h : Listing I r) (a : J → RealName A) (V : Ultra A) :
    Arr (obj V (inputName r a)) (obj V I) (reals V) := by
  rw [reals,naturals,basis,power_obj]
  exact zip_arr V h (s := real ∘ a) (fun j => detected fun W _ => by rw [← mem_obj,← power_obj];exact (real_chart W).typed (a j))

theorem label_arr (h : Listing I r) (k : Listing D s) (g : J → K → RealName A) (V : Ultra A) :
    Arr (obj V (labelName r s g)) (product (obj V I) (obj V D)) (reals V) := by
  rw [prod_obj]
  exact real_zip (h.crossed k) (fun i => g i.1 i.2) V

theorem zipped_inputs (h : Listing I r) (a : J → RealName A) :
    readTuple r (inputName r a) = a := by
  funext j
  have eq : (⊤ : A) ≤ beq (real (readTuple r (inputName r a) j)) (real (a j)) :=
    detected fun V _ => (eq_obj V).mp (read_true V (real_zip h a V)
      (zip_point V r (real ∘ a) j))
  funext n
  simpa only [top_inf_eq] using real_eq.mp eq n
end IU.Model1636.Extension
