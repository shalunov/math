import StreamPositions1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P Q R : InternalForcing M} {G : Set R.Conditions}
  {I K X S F Y r e : ZFSet.{u}}

/-- One function in the second extension decodes every function there
from a function in the first extension, with the same domain. -/
def OldTables (U N I K D : ZFSet.{u}) :=
  D ∈ N ∧ IsFunc K K D ∧ ∀ Y ∈ N, IsFunc I K Y →
    ∃ C ∈ U, IsFunc I K C ∧ ∀ i ∈ I, ∀ z, pair i z ∈ C →
      ∀ y, pair z y ∈ D ↔ pair i y ∈ Y

theorem retrieve_choice {C T i z : ZFSet.{u}} (v : OrdinalSet K)
    (a : ∅ ∈ K) (c : IsFunc I K C) (f : IsFunc I K Y)
    (u : i ∈ I) (b : pair i z ∈ C) (h : ∀ y ∈ K, pair z y ∈ T ↔ pair i y ∈ Y) :
    ∀ y, pair z y ∈ DefaultLeast K K T ↔ pair i y ∈ Y := by
  obtain ⟨y,t,_⟩ := f.2 i u
  have m := (pair_mem_prod.mp (f.1 t)).2
  have l := (pair_mem_prod.mp (c.1 b)).2
  have p : pair z y ∈ DefaultLeast K K T := by
    refine rel_mem.mpr ⟨l,m,.inl ⟨(h y m).mpr t,?_⟩⟩
    rintro ⟨x,j,s⟩
    have eq := func_single f ((h x (v.1 _ m _ j)).mp s) t
    exact mem_irrefl _ (eq ▸ j)
  exact fun _ => ⟨fun q => func_single (least_func K T v a) p q ▸ t,
    fun q => func_single f t q ▸ p⟩

include B in
theorem symbol_relation (W : TransitiveZFC M) (h : IsProduct P Q R)
    (g : Generic R G) (v : Square M K)
    (k : Roster M K Q.carrier r) (c : Roster M K (prod K K) e) :
    ∃ J ∈ extension R G, ∀ d ∈ K, ∀ y ∈ K, pair d y ∈ J ↔
      ReadSymbol K Q.carrier r e (fun x => ∃ q ∈ h.right G, q.val = x) d y := by
  have u := generic_space B.axioms g
  have inc := stock_in_extension R g B.axioms.basic
  obtain ⟨V,m,b⟩ := filter_in_extension B
    (h.project (B.axioms.basic.checkFragment R).toGroundBase g).2
  let J := relation K K (fun d y => ∃ a ∈ K,
    (∃ z ∈ extension R G, z = pair a y ∧ pair d z ∈ e) ∧
    ∃ x ∈ Q.carrier, pair a x ∈ r ∧ x ∈ V)
  have km := inc v.mem
  have p := ((two (inc k.mem) (inc c.mem)).cons (inc Q.carrier_mem)).cons (h.right_models B W g m)
  have t := (p.cons km).cons km
  have jm : J ∈ extension R G := relation_mem u km km p (by space_def u t)
  refine ⟨J,jm,fun d i y j => ?_⟩
  constructor
  · intro f
    obtain ⟨_,_,a,s,⟨_,_,rfl,w⟩,x,o,q,z⟩ := rel_mem.mp f
    exact ⟨a,s,w,x,o,q,(b x).mp z⟩
  rintro ⟨a,s,w,x,o,q,z⟩
  exact rel_mem.mpr ⟨i,j,a,s,⟨_,u.pairing (u.down km s) (u.down km j),rfl,w⟩,
    x,o,q,(b x).mpr z⟩

include B in
theorem old_tables (W : TransitiveZFC M) (h : IsProduct P Q R) (g : Generic R G)
    (w : IsCohen M X omega Q) (cl : ClosedIn P) (v : Square M K)
    (i : AtMost M K I) (ch : Chain R K) (size : Below M Q.carrier K)
    (s : Sequences (extension P (h.left G)) omega K S)
    (m : Below (extension P (h.left G)) S K) :
    ∃ D, OldTables (extension P (h.left G)) (extension R G) I K D := by
  obtain ⟨F,fm,idx⟩ := m
  obtain ⟨r,k⟩ := roster_exists B v ⟨Q.carrier_mem,size⟩
  obtain ⟨e,c⟩ := roster_exists B v ((v.self B).times B (v.self B) v)
  obtain ⟨J,jm,j⟩ := symbol_relation B W h g v k c
  have a := (h.project (B.axioms.basic.checkFragment R).toGroundBase g).1
  have u := generic_space B.axioms g
  have inc := stock_in_extension P a B.axioms.basic
  have l := h.left_models B W g
  have km := inc v.mem
  have wm := inc B.nat
  have tm := retrieve_mem u (l km) (l wm) (l s.1) (l fm) jm
  have b := v.nat omega_zero
  refine ⟨_,least_in u (l km) (l km) b tm,least_func K _ v.inf.1.1 b,?_⟩
  intro Y y f
  have q := lift_stream B (cohen_law B h w cl g) g v i ch k c y f
  rw [h.project_eq g] at q
  obtain ⟨H,hm,t⟩ := q
  obtain ⟨C,cm,d,read⟩ := t.collapse (generic_space B.axioms a) (inc i.1) km wm s hm fm idx j
  exact ⟨C,cm,d,fun x o z e => retrieve_choice v.inf.1.1 b d f o e (read x o z e)⟩

end IU1634.Internal
