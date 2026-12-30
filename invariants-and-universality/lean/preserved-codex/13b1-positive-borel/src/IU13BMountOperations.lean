import IU13BMountFiber
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

def SkOp (M : ZFCModel.{0}) (P C w s y : M.obj) :=
  ∃ n V E i A, M.mem n w ∧ M.mem i n ∧ codes M n P V ∧ M.mem s V ∧
    (∀ L, ClosedTable M n P P V V L → M.atPair L E E) ∧
    SkFiber M P n E i s A ∧ M.atPair C A y

theorem sk_op_graph (M : ZFCModel.{0}) (P C I : M.obj) :
    ∃ K, M.Rel (M.power I) P K (SkOp M P C M.omega) := by
  have form : Uniform (fun M z => SkOp M (z 5) (z 6) (z 7) (z 0) (z 1)) := by
    unfold SkOp
    repeat first | apply skFiber_form | apply table_form | apply codes_form | apply entryF | apply memF | apply con | apply toF | apply allF | apply exF
  obtain ⟨φ,d⟩ := form
  exact M.relate (M.power I) P (push P (push C (M.env M.omega)))
    (fun z => SkOp M (z 2) (z 3) (z 4) (z 0) (z 1)) ⟨φ,d M⟩

theorem Shell.witnesses (h : Shell M P D K H)
    (p : M.Product M.omega P I) (ch : Chooses M P C)
    (k : M.Rel (M.power I) P K (SkOp M P C M.omega)) :
    Witnesses M P H := by
  intro n nw V v E g i ni s m e
  obtain ⟨A,a⟩ := skFiber_set M P n E i s
  have b : M.sub A P := fun _ u => ((a _).mp u).1
  obtain ⟨t,te,c⟩ := e
  obtain ⟨l,u⟩ := ch A b ⟨_,(a _).mpr ⟨(c.2.1.2 _ ni).1,t,te,c,(c.2.1.2 _ ni).2⟩⟩
  have sp : M.mem s (M.power I) := by
    apply (M.laws.power_spec _ _).mpr
    intro z zs
    obtain ⟨j,jn,eq⟩ := m.1 _ zs
    exact (p _).mpr ⟨j,_,M.omega_ord.1 _ nw _ jn,(c.1.2 _ jn).1,eq⟩
  have sk := (k.2 s _ sp (b _ u)).mpr
    ⟨n,V,E,i,A,nw,ni,v,(v s).mpr c.1,fun L cl => g L ((table_closed v v).mp cl),a,l⟩
  obtain ⟨yp,z,ze,col,j⟩ := (a _).mp u
  exact ⟨z,ze,col,(map_at col.2.1 j).symm ▸ h.closed.2.2 n nw s m _ yp sk⟩
end IU13B1.Neeman
