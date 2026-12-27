import IU885SatBorel
/-! Inject a fine trace word and a new prefix into the coarse trace
and the set of fine words that can hit the piece after replacement. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

attribute [local instance] IU845.Join.same
variable {A B C D m n i j x y z F E Z V W f : M}

theorem inject_card (k : KFin A) (l : KFin B) (h : Injection f A B) : card A ≤ card B := by
  have s := (spec k).le (spec l) ⟨f,IU845.Join.maps.mp (graph845 h.1),h.2⟩
  exact le_of_not_gt (fun u => mem_irrefl _ (s _ u))

def Pack (m p q : M) := ∃ r s t u, IsOP r s p ∧ IsOP t u q ∧
  Restricts r m t ∧ Splice m s r u

theorem pack_unique (p : Pack m x y) (q : Pack m x z) : y = z := by
  obtain ⟨_,_,t,_,a,b,d,h⟩ := p
  obtain ⟨_,_,t',_,c,e,g,w⟩ := q
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp a).symm.trans (op_spec.mp c))
  obtain rfl : t = t' := ZF.ext fun i => (d i).trans (g i).symm
  obtain rfl := h.unique w
  exact (op_spec.mp b).trans (op_spec.mp e).symm

theorem unpack (hx : x ∈ₘ prod E (power m)) (hy : y ∈ₘ prod E (power m))
    (p : Pack m x z) (q : Pack m y z) : x = y := by
  obtain ⟨r,s,_,_,a,b,d,h⟩ := p
  obtain ⟨r',s',_,_,c,e,g,w⟩ := q
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp b).symm.trans (op_spec.mp e))
  obtain rfl := op_spec.mp a
  obtain rfl := op_spec.mp c
  have eq : r = r' := by
    apply ZF.ext
    intro i
    by_cases k : i ∈ₘ m
    · exact (and_iff_left k).symm.trans (((d i).symm.trans (g i)).trans (and_iff_left k))
    exact (h.outside k).symm.trans (w.outside k)
  have eq' : s = s' := by
    apply ZF.ext
    intro i
    by_cases k : i ∈ₘ m
    · exact (h.inside k).symm.trans (w.inside k)
    exact iff_of_false (fun u => k (power_spec.mp (op_mem.mp hx).2 _ u))
      (fun u => k (power_spec.mp (op_mem.mp hy).2 _ u))
  rw [eq,eq']

theorem pack_bound (k : m ∈ₘ ωₘ) (l : n ∈ₘ ωₘ) (mn : Sub m n)
    (t : Trace A m D) (w : Trace A n E) (v : Absent A m n Z)
    (r : ∀ x, x ∈ₘ V ↔ x ∈ₘ power n ∧ ¬x ∈ₘ Z) :
    card E * card (power m) ≤ card D * card V := by
  obtain ⟨F,h,b⟩ := graph_of (a:=prod E (power m)) (b:=prod D V) (Pack m)
    (by iu884_formula) (by
      intro p hp
      obtain ⟨x,s,u,j,rfl⟩ := prod_elim hp
      obtain ⟨y,g,a⟩ := (w x).mp u
      obtain ⟨z,_,e⟩ := splice (sub_trans (power_spec.mp (w.sub _ u)) (nat_sub _ l)) k s
      have c : cap x m ∈ₘ D := by
        refine (t _).mpr ⟨y,g,fun i => ?_⟩
        rw [mem_cap,a]
        exact ⟨fun q => ⟨q.1.1,q.2⟩,fun q => ⟨⟨q.1,mn _ q.2⟩,q.2⟩⟩
      have sz : Sub z n := by
        intro i hi
        rcases (e _).mp hi with f|f
        · exact mn _ f.1
        exact ((a _).mp f.2).2
      have nz : ¬ z ∈ₘ Z := by
        intro p'
        exact ((v _).mp p').2.2 y g
          (fun i h q => (e.outside q).trans ((a _).trans (and_iff_left h)))
      exact ⟨_,op_mem.mpr ⟨c,(r _).mpr ⟨power_spec.mpr sz,nz⟩⟩,
        _,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,mem_cap _ _,e⟩)
    (fun _ _ _ _ => pack_unique)
  have inj : Injection F (prod E (power m)) (prod D V) := by
    refine ⟨h,?_⟩
    intro x y z u g
    obtain ⟨hx,p⟩ := (b _ _).mp u
    obtain ⟨hy,q⟩ := (b _ _).mp g
    exact unpack hx hy p q
  have km := (k_nat _ k).power
  have kn := (k_nat _ l).power
  have ke := Column.k_subset kn w.sub
  have kd := Column.k_subset km t.sub
  have kv := Column.k_subset kn (U:=V) (fun _ j => ((r _).mp j).1)
  rw [←times_card ke km,←times_card kd kv]
  exact inject_card (ke.product km) (kd.product kv) inj

