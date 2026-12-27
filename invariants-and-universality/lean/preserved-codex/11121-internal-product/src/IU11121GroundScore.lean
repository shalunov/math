import IU11121Scale
/-! A single function in the ground universe, with no external choices
of a representative or of a finite domain in the resulting graph. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
open IU11121.Extension (Controls dControls)

def CodedScore (V : ZFCModel.{0}) (j x e t : V.obj) :=
  ∃ u a l m n, FiniteSubset V.toSets u j ∧ Controls V x e u ∧ Table V u e a ∧ Space V u l ∧
    V.mem m V.omega ∧ V.Equinum a m ∧ V.mem n V.omega ∧ V.Equinum l n ∧
    ∀ q, V.mem q t ↔ Low V m n q

theorem dCodedScore (V : ZFCModel.{0}) (j x e t : Nat) :
    V.D (fun z => CodedScore V (z j) (z x) (z e) (z t)) := by
  unfold CodedScore FiniteSubset Table Space
  repeat' first | apply dLow | apply dControls | apply D.atom | apply D.equi | apply D.sub | apply Extension.liftgraph | apply Extension.liftatom | apply D.both | apply D.some | apply D.every | apply D.iff
  all_goals cellCode V

theorem score_iff : Score V j x e t ↔ CodedScore V j x e t := by
  constructor
  · rintro ⟨u,a,l,fin,c,ta,sl,w⟩
    have h := size_spec (table_small fin.2 ta)
    have g := size_spec (finite_space fin.2 sl)
    exact ⟨u,a,l,_,_,fin,c,ta,sl,h.1,h.2,g.1,g.2,w⟩
  · rintro ⟨u,a,l,m,n,fin,c,ta,sl,hm,em,hn,en,w⟩
    obtain rfl := count_eq_num (table_small fin.2 ta) hm em
    obtain rfl := count_eq_num (finite_space fin.2 sl) hn en
    exact ⟨u,a,l,fin,c,ta,sl,w⟩

theorem dLocal (V : ZFCModel.{0}) (j x a : Nat) :
    V.D (fun z => Local V (z j) (z x) (z a)) := by
  unfold Local FiniteSubset
  repeat' first | apply dControls | apply D.sub | apply D.equi | apply Extension.liftatom | apply D.both | apply D.some
  all_goals cellCode V

def FieldOf (V : ZFCModel.{0}) (j x c : V.obj) := ∀ e, V.mem e c ↔ Local V j x e

def Ledger (V : ZFCModel.{0}) (j x c f : V.obj) :=
  FieldOf V j x c ∧ (∃ r, V.Map f c r) ∧ ∀ e, V.mem e c → Score V j x e (V.app f e)

theorem ledger (V : ZFCModel.{0}) (j x : V.obj) : ∃ c f, Ledger V j x c f := by
  obtain ⟨c,mc⟩ := V.cut (V.power x) (push j (V.env x))
    (fun z => Local V (z 1) (z 2) (z 0)) (dLocal V 1 2 0)
  have h : FieldOf V j x c := fun e => (mc e).trans (and_iff_right_of_imp fun t =>
    (V.laws.power_spec _ _).mpr t.1)
  obtain ⟨p,hp⟩ := V.cartesian V.omega V.omega
  obtain ⟨r,hr⟩ := V.relate c (V.power p) (push j (V.env x))
    (fun z => CodedScore V (z 2) (z 3) (z 0) (z 1)) (dCodedScore V 5 6 0 1)
  obtain ⟨f,m,sel⟩ := select hr (by
    intro e he
    obtain ⟨_,u,fin,dep⟩ := (h _).mp he
    obtain ⟨a,ta⟩ := tabulate V u e
    obtain ⟨l,sl⟩ := V.map_space u V.two
    obtain ⟨t,wt⟩ := low_set (number V a) (number V l)
    exact ⟨t,(V.laws.power_spec _ _).mpr (low_sub hp wt),
      score_iff.mp ⟨u,a,l,fin,dep,ta,sl,wt⟩⟩)
  exact ⟨c,f,h,⟨_,m⟩,fun e he => score_iff.mpr (sel e he)⟩

theorem value (sp : Space V j x) (L : Ledger V j x c f) (ax : V.sub e x)
    (uj : FiniteSubset V.toSets u j) (dep : Controls V x e u)
    (ta : Table V u e a) (su : Space V u d) :
    Weight (number V a) (number V d) (V.app f e) :=
  read_score sp ax (L.2.2 e ((L.1 _).mpr ⟨ax,u,uj,dep⟩)) uj dep ta su

end
end IU11121.ProductSpace

