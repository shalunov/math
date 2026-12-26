import IU823Degrees

/-! §2.2.3, internal carriers, indexed degree vectors and the joined draw.
All coordinates are sampled by disjoint subsequences of a single fair tape.
Codes and parameters belong to the very same transitive model. -/

open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
noncomputable section
namespace IU223
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {M : U} {Z : TransitiveZF M} {α : Type*} {I J : Type} {A : Box Z α}

abbrev Re (Z : TransitiveZF M) : Box Z (R M) := Box.real Z

structure ListIndex (Z : TransitiveZF M) (I : Type) where
  box : Box Z I
  inj : Function.Injective box.c
  slot : I → ℕ
  embed : Function.Injective slot
  numbered : Num box slot

def rowTape (n : ℕ) (x : Tape) : Tape := fun k => x (Nat.pair n k)

theorem vrow {x : α → Tape} {n : α → ℕ} (hx : V A (fun a => real (x a)))
    (hn : Num A n) : V A (fun a => real (rowTape (n a) (x a))) := by
  apply V.real
  exact ((((hn.up _).pair (Num.last A)).v.mem (hx.up _))).congr
    (fun _ => IU1082.mem_real _ _)

def row (Z : TransitiveZF M) (n : ℕ) (x : R M) : R M :=
  ⟨rowTape n x.val, (vrow (A:=N Z) (x:=fun _ => x.val) (V.const x.property)
    (Num.const n)).memM 0⟩

theorem vjoin {x y : α → Tape} (hx : V A (fun a => real (x a)))
    (hy : V A (fun a => real (y a))) : V A (fun a => real (join (x a,y a))) := by
  apply V.real
  let B := A.prod (N Z)
  have n := (Num.last A).up (N Z)
  have k := Num.last B
  have i := (Num.const 2).mul k
  apply (D.some (N Z) (((i.eq n).and (k.v.mem ((hx.up _).up _))).or
    ((i.succ.eq n).and (k.v.mem ((hy.up _).up _))))).congr
  rintro ⟨a,m⟩
  change (∃ j : ℕ, (2*j=m ∧ nat j ∈ real (x a)) ∨
    (2*j+1=m ∧ nat j ∈ real (y a))) ↔ join (x a,y a) m = true
  simp only [IU1082.mem_real,join]
  constructor
  · rintro ⟨j,(⟨rfl,h⟩|⟨rfl,h⟩)⟩
    · rwa [ite_eq_left (by omega),show 2*j/2=j by omega]
    · rwa [ite_eq_right (by omega),show (2*j+1)/2=j by omega]
  · intro h
    refine ⟨m/2,?_⟩
    split at h
    · exact .inl ⟨by omega,h⟩
    · exact .inr ⟨by omega,h⟩

def joined (Z : TransitiveZF M) (x y : R M) : R M :=
  ⟨join (x.val,y.val),(vjoin (A:=N Z) (x:=fun _ => x.val) (y:=fun _ => y.val)
    (V.const x.property) (V.const y.property)).memM 0⟩

def IsDeg (M : U) (d : U) : Prop := ∃ r : R M, d = deg M r.val

def degrees (Z : TransitiveZF M) : Box Z (R M) :=
  ⟨fun x => deg M x.val, ZFSet.range (fun x : R M => deg M x.val),
   (V.degree (x:=id) (V.self (Re Z))).image, fun _ => ZFSet.mem_range⟩

def lower (r : R M) (d : U) : Prop :=
  ∃ y : R M, real y.val ∈ d ∧ ActualTuringLe r.val y.val

theorem lower_deg (r y : R M) :
    lower r (deg M y.val) ↔ ActualTuringLe r.val y.val := by
  constructor
  · rintro ⟨z,h,l⟩
    exact l.trans ((actualDegree_eq_iff _ _).mp ((mem_deg z.property).mp h)).1
  · exact fun h => ⟨y,(mem_deg y.property).mpr rfl,h⟩

def degreeLE (M d e : U) := ∃ x : R M, d = deg M x.val ∧ lower x e

theorem degreeLE_deg (r : R M) (e : U) : degreeLE M (deg M r.val) e ↔ lower r e := by
  constructor
  · rintro ⟨x,h,⟨z,hz,l⟩⟩
    have m : real r.val ∈ deg M x.val := h ▸ (mem_deg r.property (r:=r.val)).mpr rfl
    exact ⟨z,hz,(((actualDegree_eq_iff _ _).mp ((mem_deg r.property).mp m)).1).trans l⟩
  · exact fun h => ⟨r,rfl,h⟩

theorem dlower {r : α → R M} {e : α → U}
    (hr : V A (fun a => real (r a).val)) (he : V A e) :
    D A (fun a => lower (r a) (e a)) := by
  apply D.ex (Re Z)
  exact ((V.snd A (Re Z)).mem (he.up _)).and
    (D.turing (x:=fun p => (r p.1).val) (p:=Prod.snd) (hr.up _) (V.snd A (Re Z)))

variable (L : ListIndex Z I)

def vec (b : I → U) : U := ZFSet.range (fun i => pair (L.box.c i) (b i))

theorem vec_mem (b : I → U) (i : I) (d : U) :
    pair (L.box.c i) d ∈ vec L b ↔ b i = d := by
  rw [vec,ZFSet.mem_range]
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨e,r⟩ := ZFSet.pair_injective h
    exact L.inj e ▸ r
  · exact fun h => ⟨i,congrArg _ h⟩

def IsVec (v : U) := v ∈ M ∧ ∃ b : I → U, (∀ i, IsDeg M (b i)) ∧ v = vec L b

theorem vvec {b : α → I → U} (hb : V (A.prod L.box) (fun p => b p.1 p.2))
    (hd : ∀ a i, IsDeg M (b a i)) : V A (fun a => vec L (b a)) := by
  let B := L.box.prod (degrees Z)
  apply V.subset B
  · intro a v h
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
    obtain ⟨r,hr⟩ := hd a i
    exact (B.spec _).mpr ⟨(i,r),congrArg (pair (L.box.c i)) hr.symm⟩
  have left := V.fst A B
  have right := V.snd A B
  have h := hb.comp (B:=A.prod B) (r:=fun p => (p.1,p.2.1))
    (left.pairing ((V.fst L.box (degrees Z)).comp (r:=Prod.snd) right))
  exact (h.eq ((V.snd L.box (degrees Z)).comp (r:=Prod.snd) right)).congr
    fun p => (vec_mem L _ _ _).symm

structure Base where
  a : I → R M
  inside : V L.box (fun i => real (a i).val)

variable {L} (a : Base L)

def sample (x : R M) (i : I) : R M := joined Z (a.a i) (row Z (L.slot i) x)
def draw (x : R M) (i : I) : U := deg M (sample a x i).val

theorem vsample {x : α → R M} {i : α → I}
    (hx : V A (fun p => real (x p).val)) (hi : V A (fun p => L.box.c (i p))) :
    V A (fun p => real (sample a (x p) (i p)).val) :=
  vjoin (x:=fun p => (a.a (i p)).val) (y:=fun p => rowTape (L.slot (i p)) (x p).val)
    (a.inside.comp (r:=i) hi) (vrow (x:=fun p => (x p).val) hx (L.numbered.comp (f:=i) hi))

theorem vdraw : V (Re Z) (fun x => vec L (draw a x)) :=
  vvec L (V.degree (x:=fun p : R M × I => sample a p.1 p.2)
    (vsample a (x:=Prod.fst) (i:=Prod.snd) (V.fst _ _) (V.snd _ _)))
    fun x i => ⟨sample a x i,rfl⟩

theorem draw_isVec (x : R M) : IsVec L (vec L (draw a x)) :=
  ⟨(vdraw a).memM x,draw a x,fun i => ⟨sample a x i,rfl⟩,rfl⟩

/-- A total family on all model degree vectors. A single model graph codes
the values at all indices. Values off the domain are immaterial. -/
structure Family (L : ListIndex Z I) (K : ListIndex Z J) where
  fn : J → U → U
  degree : ∀ j v, IsVec L v → IsDeg M (fn j v)
  graph : ∃ g ∈ M, ∀ j v, IsVec L v → ∀ t,
    pair (pair (K.box.c j) v) t ∈ g ↔ t = fn j v

variable {K : ListIndex Z J} (F : Family L K)

def out (j : J) (x : R M) := F.fn j (vec L (draw a x))

theorem out_deg (j : J) (x : R M) : IsDeg M (out a F j x) :=
  F.degree j _ (draw_isVec a x)

theorem vout {x : α → R M} {j : α → J}
    (hx : V A (fun p => real (x p).val)) (hj : V A (fun p => K.box.c (j p))) :
    V A (fun p => out a F (j p) (x p)) := by
  obtain ⟨g,hg,e⟩ := F.graph
  apply V.by_graph (degrees Z)
  · intro p
    obtain ⟨r,h⟩ := out_deg a F (j p) (x p)
    exact ((degrees Z).spec _).mpr ⟨r,h.symm⟩
  have h := hj.pairing ((vdraw a).comp (r:=x) hx)
  exact (((h.up _).pairing (V.snd A (degrees Z))).mem (V.const hg)).congr
    (fun p => e _ _ (draw_isVec a (x p.1)) _)

end IU223
