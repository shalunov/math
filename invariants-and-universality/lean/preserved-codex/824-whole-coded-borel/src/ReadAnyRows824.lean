import ReadAnyGround824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace Brief824.Degree.ReadAny
open Relative
variable {V : ZFCModel.{0}} (h : ZF V.toSets) (z : choice V.toSets)
variable {C L B R : V.obj}

def upper (V : ZFCModel.{0}) (L B R i p : V.obj) :=
  ∀ x, V.mem x B → V.atPair R i x → V.atPair L x p

def rowSup (V : ZFCModel.{0}) (C L B R i p : V.obj) :=
  upper V L B R i p ∧ ∀ y, V.mem y C → upper V L B R i y → V.atPair L p y

theorem dUpper (V : ZFCModel.{0}) (L B R i p : Nat) :
    V.D (fun s => upper V (s L) (s B) (s R) (s i) (s p)) := by
  unfold upper
  int16410

theorem dSup (V : ZFCModel.{0}) (C L B R i p : Nat) :
    V.D (fun s => rowSup V (s C) (s L) (s B) (s R) (s i) (s p)) := by
  unfold rowSup
  refine (dUpper V L B R i p).both ?_
  apply D.every
  exact (D.atom V 0 (C+1)).imp ((dUpper V (L+1) (B+1) (R+1) (i+1) 0).imp (D.atPair V (L+1) (p+1) 0))

variable (dom : ∀ p, V.mem p C ↔ code V.toSets p)
variable (ord : orderGraph V.toSets L) (u : ∀ p, V.mem p B → code V.toSets p)

include ord u in
theorem upper_iff {p : V.obj} (c : code V.toSets p) (i : V.obj) :
    upper V L B R i p ↔ ∀ x, V.mem x B ∧ V.atPair R i x →
      aeLe V.toSets (event V.toSets x) (event V.toSets p) :=
  ⟨fun s x d => ((ord x p).mp (s x d.1 d.2)).2.2,
    fun s x a b => (ord x p).mpr ⟨u x a,c,s x ⟨a,b⟩⟩⟩

include dom ord u in
theorem row_iff {p : V.obj} (c : V.mem p C) (i : V.obj) :
    rowSup V C L B R i p ↔ eventSup V (fun x => V.mem x B ∧ V.atPair R i x) p := by
  have cp := (dom p).mp c
  constructor
  · rintro ⟨w,s⟩
    refine ⟨cp,(upper_iff ord u cp i).mp w,?_⟩
    intro t ct a
    exact ((ord p t).mp (s t ((dom t).mpr ct) ((upper_iff ord u ct i).mpr a))).2.2
  rintro ⟨_,w,s⟩
  refine ⟨(upper_iff ord u cp i).mpr w,?_⟩
  intro t ct a
  have c' := (dom t).mp ct
  exact (ord p t).mpr ⟨cp,c',s t c' ((upper_iff ord u c' i).mp a)⟩

include h z u in
/-- Use the ground order graph and internal Choice to select one code
for each supremum simultaneously over the entire ground omega. -/
theorem rows (R : V.obj) :
    ∃ A, events V.toSets A ∧ ∀ i, nat V.toSets i →
      eventSup V (fun x => V.mem x B ∧ V.atPair R i x) (V.app A i) := by
  obtain ⟨C,d⟩ := code_domain h
  obtain ⟨L,l⟩ := internal_order h
  obtain ⟨F,m⟩ := V.relate V.omega C (push C (push L (push B (V.env R))))
    (fun s => rowSup V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1)) (dSup V 5 6 7 8 0 1)
  change V.Rel V.omega C F (rowSup V C L B R) at m
  have w (i : V.obj) (_ : V.mem i V.omega) : ∃ p, V.mem p C ∧ rowSup V C L B R i p := by
    obtain ⟨X,e⟩ := V.cut B (push R (V.env i)) (fun s => V.atPair (s 1) (s 2) (s 0)) (by int16410)
    change ∀ x, V.mem x X ↔ V.mem x B ∧ V.atPair R i x at e
    obtain ⟨p,v⟩ := sup_exists h z X (fun _ t => u _ ((e _).mp t).1)
    have a := (d p).mpr v.1
    have g : (fun x => V.mem x X) = (fun x => V.mem x B ∧ V.atPair R i x) :=
      funext fun x => propext (e x)
    rw [g] at v
    exact ⟨p,a,(row_iff d l u a i).mpr v⟩
  obtain ⟨A,g,t⟩ := ZFCModel.select m w
  exact ⟨A,⟨⟨C,g⟩,fun i a => (d _).mp (g.2 i a).1⟩,
    fun i a => (row_iff d l u (g.2 i a).1 i).mp (t _ a)⟩
end Brief824.Degree.ReadAny
