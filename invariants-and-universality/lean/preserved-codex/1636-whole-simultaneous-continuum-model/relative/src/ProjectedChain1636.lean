import ProjectedBound1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}

/-- A family of comparable projections with ordinal annotations. -/
def Progress (Q : Poset V) (H : V.obj → V.obj → V.obj → Prop) (x y : V.obj) :=
  Refines Q (π₀ V y) (π₀ V x) ∧ V.mem (π₁ V x) (π₁ V y) ∧ H (π₀ V y) (π₁ V x) (π₁ V y)

variable {H : V.obj → V.obj → V.obj → Prop}

theorem common_floor (d : Coded V Q) (cl : ClosedAt Q V.omegaOne) (hq : Q.valid q)
    (sz : V.AtMost S V.omegaOne) (u : ∀ x, V.mem x S → Refines Q (π₀ V x) q)
    (lin : Ordered V (Progress Q H) S) :
    ∃ w, Refines Q w q ∧ ∀ x, V.mem x S → Refines Q w (π₀ V x) := by
  obtain ⟨D,_,e,_⟩ := d
  obtain ⟨Y,a,b⟩ := image_sub (fieldDF V false) S D (fun _ h => (e _).mpr (u _ h).1)
  obtain ⟨w,lo,t⟩ := cl _ hq _ (IU16410.ZFCModel.trans b sz)
    (fun _ h => by obtain ⟨x,hx,rfl⟩ := (a _).mp h; exact u x hx) (by
      intro i j hi hj
      obtain ⟨x,hx,rfl⟩ := (a _).mp hi
      obtain ⟨y,hy,rfl⟩ := (a _).mp hj
      rcases lin _ _ hx hy with rfl|l|l
      · exact .inl (self (u _ hx).1)
      · exact .inr l.1
      exact .inl l.1)
  exact ⟨w,lo,fun x h => t _ ((a _).mpr ⟨x,h,rfl⟩)⟩

structure Advance (Q : Poset V) (H : V.obj → V.obj → V.obj → Prop) : Prop where
  formula : Internal3 V H
  step : ∀ q A, Q.valid q → V.mem A V.omegaTwo →
    ∃ w b, Refines Q w q ∧ V.mem b V.omegaTwo ∧ V.mem A b ∧ H w A b
  down : ∀ {w r x y}, Refines Q w r → H r x y → H w x y
  less : ∀ {w x y z}, V.mem y V.omegaTwo → V.mem x y → H w y z → H w x z

def Place (Q : Poset V) (H : V.obj → V.obj → V.obj → Prop) (q t x : V.obj) :=
  Refines Q (π₀ V x) q ∧ V.mem (π₁ V x) V.omegaTwo ∧ V.mem t (π₁ V x) ∧ H (π₀ V x) t (π₁ V x)

theorem place_set (d : Coded V Q) (a : Advance Q H) (q t : V.obj) :
    ∃ X, (∀ x, V.mem x X → Place Q H q t x) ∧
      ∀ w b, Refines Q w q → V.mem b V.omegaTwo → V.mem t b → H w t b → V.mem (V.ordered w b) X := by
  obtain ⟨D,_,e,_⟩ := id d
  obtain ⟨Y,l⟩ := V.cartesian D V.omegaTwo
  obtain ⟨X,m⟩ := V.defineSet Y (Place Q H q t) (by
    have i := fieldDF V false (DF.input V)
    have j := fieldDF V true (DF.input V)
    exact (refinesDP d i (DF.const _ _)).both ((DP.mem j (DF.const _ _)).both
      ((DP.mem (DF.const _ _) j).both (a.formula i (DF.const _ _) j))))
  refine ⟨X,fun _ h => ((m _).mp h).2,fun w b s hb tb p => ?_⟩
  apply (m _).mpr
  exact ⟨(l _).mpr ⟨_,_,(e _).mpr s.1,hb,rfl⟩,by
    simp only [Place,π₀_pair,π₁_pair];exact ⟨s,hb,tb,p⟩⟩

theorem rise (d : Coded V Q) (cl : ClosedAt Q V.omegaOne) (a : Advance Q H)
    (hq : Q.valid q) (ht : V.mem t V.omegaTwo) (sz : V.AtMost S V.omegaOne)
    (u : ∀ x, V.mem x S → Place Q H q t x) (lin : Ordered V (Progress Q H) S) :
    ∃ w b, Refines Q w q ∧ V.mem b V.omegaTwo ∧ V.mem t b ∧ H w t b ∧
       ∀ x, V.mem x S → Progress Q H x (V.ordered w b) := by
  obtain ⟨w,l,h⟩ := common_floor d cl hq sz (fun _ i => (u _ i).1) lin
  obtain ⟨Y,m,n⟩ := image_sub (fieldDF V true) S V.omegaTwo (fun _ i => (u _ i).2.1)
  have sub : V.sub Y V.omegaTwo := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (m _).mp hy
    exact (u _ hx).2.1
  obtain ⟨i,hi,b⟩ := regular (inf_one V) V.laws.omegaTwo_spec sub (IU16410.ZFCModel.trans n sz)
  obtain ⟨j,hj,tj,ij⟩ := taller ht hi
  obtain ⟨z,r,zw,hr,jr,g⟩ := a.step _ _ l.1 hj
  have tr := (inf_two V).1.1.2.1 _ hr _ jr
  refine ⟨z,r,zw.trans l,hr,tr _ tj,a.less hj tj g,?_⟩
  intro x hx
  have v := (inf_two V).1.1.2.1 _ hj _ ij _ (b _ ((m _).mpr ⟨_,hx,rfl⟩))
  simp only [Progress,π₀_pair,π₁_pair]
  exact ⟨zw.trans (h _ hx),tr _ v,a.less hj v g⟩

end IU1636.Relative
