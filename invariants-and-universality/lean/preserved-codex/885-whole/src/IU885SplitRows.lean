import IU885Card

/-! Slicing an internally finite relation and its converse. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {X Y E x y p T U S R F : M}

theorem relation (X Y : M) (P : M → M → Prop)
    (d : FO (fun e : Bool → M => P (e false) (e true))) :
    ∃ E, Sub E (prod X Y) ∧ ∀ x y, edge E x y ↔ x ∈ₘ X ∧ y ∈ₘ Y ∧ P x y := by
  have h : FO (fun e : Unit → M => ∃ x y, IsOP x y (e ()) ∧ P x y) := by
    apply FO.ex
    apply FO.ex
    apply FO.and
    · iu884_formula
    obtain ⟨φ,hφ⟩ := d
    let j : M ⊕ Bool → M ⊕ ((Unit ⊕ Unit) ⊕ Unit) := Sum.map id
      (fun i => if i then Sum.inr () else Sum.inl (Sum.inr ()))
    refine ⟨φ.relabel j, fun e => ?_⟩
    rw [FirstOrder.Language.Formula.realize_relabel]
    let v := fun i : Bool => if i then FO.last e else FO.last (FO.liftEnv e)
    have he : Sum.elim id e ∘ j = Sum.elim id v := by
      funext z
      rcases z with z|(_|_) <;> rfl
    rw [he]
    exact hφ v
  obtain ⟨E,g⟩ := separation (prod X Y) (fun p => ∃ x y, IsOP x y p ∧ P x y) h
  refine ⟨E,fun _ u => ((g _).mp u).1,fun x y => ?_⟩
  rw [edge_iff,g,op_mem]
  constructor
  · rintro ⟨⟨a,b⟩,u,v,m,l⟩
    obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp m)
    exact ⟨a,b,l⟩
  · exact fun ⟨a,b,l⟩ => ⟨⟨a,b⟩,_,_,op_spec.mpr rfl,l⟩

def Slice (E x S : M) := ∀ y, y ∈ₘ S ↔ edge E x y

theorem slice (e : Sub E (prod X Y)) (x : M) : ∃ S, Slice E x S := by
  obtain ⟨S,h⟩ := separation Y (fun y => edge E x y) (by iu884_formula)
  exact ⟨S,fun y => (h y).trans (and_iff_right_of_imp
    (fun r => (op_mem.mp (e _ (edge_iff.mp r))).2))⟩

theorem Slice.sub (s : Slice E x S) (e : Sub E (prod X Y)) : Sub S Y :=
  fun _ h => (op_mem.mp (e _ (edge_iff.mp ((s _).mp h)))).2

def Rows (E T U : M) :=
  ∀ p, p ∈ₘ U ↔ p ∈ₘ E ∧ ∃ x y, IsOP x y p ∧ x ∈ₘ T

theorem rows (E T : M) : ∃ U, Rows E T U :=
  separation E (fun p => ∃ x y, IsOP x y p ∧ x ∈ₘ T) (by iu884_formula)

omit [ZF M] in
theorem Rows.sub (r : Rows E T U) : Sub U E := fun _ h => ((r _).mp h).1

theorem Rows.mem (r : Rows E T U) : op x y ∈ₘ U ↔ op x y ∈ₘ E ∧ x ∈ₘ T := by
  rw [r]
  constructor
  · rintro ⟨a,i,j,h,k⟩
    obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp h)
    exact ⟨a,k⟩
  · exact fun ⟨a,k⟩ => ⟨a,x,y,op_spec.mpr rfl,k⟩

theorem Rows.all (e : Sub E (prod X Y)) : Rows E X E := by
  refine fun p => ⟨fun a => ?_,fun h => h.1⟩
  obtain ⟨x,y,h,_,rfl⟩ := prod_elim (e p a)
  exact ⟨a,x,y,op_spec.mpr rfl,h⟩

theorem Rows.empty (r : Rows E ∅ₘ U) : U = ∅ₘ := by
  apply no_empty
  intro p h
  obtain ⟨_,x,_,_,a⟩ := (r p).mp h
  exact (zero x a).elim

theorem Rows.add (k : KFin E) (r : Rows E T U) (a : Adds T x R) (g : ¬ x ∈ₘ T)
    (d : Rows E R F) (s : Slice E x S) (l : KFin S) : card F = card U + card S := by
  have q : ∀ p, p ∈ₘ prod (pair x x) S ↔ ∃ y, p = op x y ∧ edge E x y := by
    intro p
    constructor
    · intro hp
      obtain ⟨i,j,h,u,rfl⟩ := prod_elim hp
      obtain rfl : i = x := (pair_spec.mp h).elim id id
      exact ⟨j,rfl,(s j).mp u⟩
    · rintro ⟨y,rfl,h⟩
      exact op_mem.mpr ⟨pair_spec.mpr (.inl rfl),(s y).mpr h⟩
  have dis : ∀ p, p ∈ₘ U → ¬ p ∈ₘ prod (pair x x) S := by
    intro p h t
    obtain ⟨y,rfl,_⟩ := (q p).mp t
    exact g (r.mem.mp h).2
  have un : Cup U (prod (pair x x) S) F := by
    intro p
    rw [d,r,q]
    constructor
    · rintro ⟨h,i,j,b,v⟩
      rcases (a i).mp v with t|rfl
      · exact .inl ⟨h,i,j,b,t⟩
      · exact .inr ⟨j,op_spec.mp b,_,h,b⟩
    · rintro (⟨h,i,j,b,v⟩|⟨y,rfl,h⟩)
      · exact ⟨h,i,j,b,(a _).mpr (.inl v)⟩
      · exact ⟨edge_iff.mp h,_,_,op_spec.mpr rfl,(a _).mpr (.inr rfl)⟩
  rw [sum_card (Column.k_subset k r.sub) ((singleton x).1.product l) dis un,
    times_card (singleton x).1 l,(singleton x).2,one_mul]

theorem flip_rows (k : KFin X) (l : KFin Y) (e : Sub E (prod X Y)) :
    ∃ F, Sub F (prod Y X) ∧ (∀ y x, edge F y x ↔ edge E x y) ∧ card F = card E := by
  obtain ⟨F,r,h⟩ := relation Y X (fun y x => edge E x y) (by iu884_formula)
  have b : ∀ y x, edge F y x ↔ edge E x y := by
    refine fun y x => (h y x).trans ⟨fun p => p.2.2,fun p => ?_⟩
    have a := op_mem.mp (e _ (edge_iff.mp p))
    exact ⟨a.2,a.1,p⟩
  let P := fun p q : M => ∃ x y, IsOP x y p ∧ IsOP y x q
  have uniq : ∀ p q r, P p q → P p r → q = r := by
    rintro p q u ⟨x,y,a,c⟩ ⟨i,j,d,g⟩
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp a).symm.trans (op_spec.mp d))
    exact (op_spec.mp c).trans (op_spec.mp g).symm
  have back : ∀ p q, P p q → P q p := fun _ _ ⟨x,y,i,j⟩ => ⟨y,x,j,i⟩
  obtain ⟨f,m,v⟩ := graph_of (a:=F) (b:=E) P (by iu884_formula) (by
    intro p hp
    obtain ⟨y,x,_,_,rfl⟩ := prod_elim (r p hp)
    exact ⟨op x y,edge_iff.mp ((b y x).mp (edge_iff.mpr hp)),_,_,op_spec.mpr rfl,op_spec.mpr rfl⟩)
    (fun p _ => uniq p)
  refine ⟨F,r,b,bij_card (Column.k_subset (l.product k) r) (Column.k_subset (k.product l) e)
    (f:=f) ⟨m,fun _ _ _ a c => uniq _ _ _ (back _ _ ((v _ _).mp a).2) (back _ _ ((v _ _).mp c).2),?_⟩⟩
  intro p hp
  obtain ⟨x,y,_,_,rfl⟩ := prod_elim (e p hp)
  exact ⟨op y x,(v _ _).mpr ⟨edge_iff.mp ((b y x).mpr (edge_iff.mpr hp)),_,_,op_spec.mpr rfl,op_spec.mpr rfl⟩⟩

