import B2DiracSum
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

theorem diracMass.above (d : diracMass V Y f K) (i : V.mem x Y) (a : V.sub B Y) (v : V.obj) :
    bitLess V V.omega v (massValue V K x B) ↔
      V.mem (V.app f x) B ∧ bitLess V V.omega v V.omega := by
  by_cases c : V.mem (V.app f x) B
  · rw [(d _ _ i a).1 c,and_iff_right c]
  rw [(d _ _ i a).2 c]
  exact iff_of_false (noMassBelow _ _) (fun q => c q.1)

theorem diracMass.kernel (h : lineModel V X b Y) (m : orderBorelMap V Y f)
    (j : V.Product Y (V.power Y) D) (p : V.Map K D X)
    (d : diracMass V Y f K) : orderMarkov V X Y K := by
  refine ⟨⟨_,j,p⟩,fun _ i => (d _ _ i (fun _ y => y)).1 (m.1.2 _ i).1,
    fun _ i => (d _ _ i (fun _ q => (V.laws.empty_spec _ q).elim)).2 (V.laws.empty_spec _),
    fun _ i _ _ w _ => d.add h.1 i w,?_⟩
  intro B a v _
  by_cases e : bitLess V V.omega v V.omega
  · obtain ⟨A,r,g⟩ := m.2 _ a
    exact ⟨A,r,fun _ i => (g _ i).trans ((and_iff_left e).symm.trans (d.above i a.1 v).symm)⟩
  have o : orderLineOpen V Y V.empty :=
    ⟨fun _ b => (V.laws.empty_spec _ b).elim,fun _ b => (V.laws.empty_spec _ b).elim⟩
  exact ⟨_,⟨o.1,fun _ _ q => q _ o⟩,fun _ i =>
    iff_of_false (V.laws.empty_spec _) (fun w => e ((d.above i a.1 _).mp w).2)⟩

def evaluatesAbove (V : ZFCModel.{0}) (Y A K v x : V.obj) :=
  ∃ B, (∀ y, V.mem y B ↔ V.mem y Y ∧ V.atPair A x y) ∧
    bitLess V V.omega v (massValue V K x B)

def orderKernelTests (V : ZFCModel.{0}) (X Y A : V.obj) :=
  ∀ K, orderMarkov V X Y K → ∀ v, V.mem v X → orderEvent V Y (evaluatesAbove V Y A K v)

theorem orderKernelTests.trace (h : lineModel V X b Y) (u : orderKernelTests V X Y A)
    (m : orderBorelMap V Y f) : orderEvent V Y (fun x => V.atPair A x (V.app f x)) := by
  obtain ⟨K,_,j,p,d⟩ := diracMass.graph h m.1
  obtain ⟨D,r,t⟩ := u K (d.kernel h m j p) V.empty h.1.endpoints.1
  refine ⟨D,r,fun x i => (t _ i).trans ?_⟩
  constructor
  · rintro ⟨B,w,l⟩
    exact ((w _).mp ((d.above i (fun _ z => ((w _).mp z).1) _).mp l).1).2
  intro l
  obtain ⟨B,q⟩ := V.cut Y (push A (V.env x)) (fun s => V.atPair (s 1) (s 2) (s 0)) (by int16410)
  change ∀ y, V.mem y B ↔ V.mem y Y ∧ V.atPair A x y at q
  have pos : bitLess V V.omega V.empty V.omega :=
    ⟨_,V.laws.infinity.1.1,fun _ e => (V.laws.empty_spec _ e).elim,V.laws.empty_spec _,V.laws.infinity.1.1⟩
  exact ⟨B,q,(d.above i (fun _ z => ((q _).mp z).1) _).mpr ⟨(q _).mpr ⟨(m.1.2 _ i).1,l⟩,pos⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
