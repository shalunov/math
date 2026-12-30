import B2StrategyRead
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

variable {r : Bool}

/-- Separation and selection in V produce the complete response map,
including every nonstandard turn in the internal omega. -/
theorem table_realizes (V : ZFCModel.{0}) (r : Bool) (T : V.obj) :
    ∃ f, causalTable V r f ∧ ∀ x, V.mem x (C V) → playsTable V r T x (V.app f x) := by
  obtain ⟨_,z⟩ := V.relate (C V) (C V) (push T (V.env V.omega))
    (fun s => ∀ n, V.mem n (s 3) → (V.mem n (s 1) ↔ tableBit V r (s 2) n (s 0)))
    (by repeat first | apply ZFCModel.D.every | apply ZFCModel.D.imp | apply ZFCModel.D.iff |
          apply ZFCModel.D.atom | apply tableBit.definable)
  have l (x : V.obj) : ∃ y, V.mem y (C V) ∧ playsTable V r T x y := by
    obtain ⟨y,b⟩ := V.cut V.omega (push T (V.env x))
      (fun s => tableBit V r (s 1) (s 0) (s 2)) (by apply tableBit.definable)
    exact ⟨y,(V.laws.power_spec _ _).mpr (fun _ m => ((b _).mp m).1),
      fun _ m => (b _).trans (and_iff_right m)⟩
  obtain ⟨f,p,t⟩ := select z (fun x _ => l x)
  refine ⟨f,⟨p,?_⟩,t⟩
  intro n i x y a b m
  exact (t _ a _ i).trans ((tableBit.move m).trans (t _ b _ i).symm)

/-- Internally record only legal rows, even though unused rows could
not affect any legal play. -/
theorem causalTable.rows (p : causalTable V r f) :
    ∃ T, (∀ t, V.mem t T → ∃ n u, V.mem n V.omega ∧ V.mem u (C V) ∧ t = V.ordered n u) ∧
      ∀ x, V.mem x (C V) → playsTable V r T x (V.app f x) := by
  obtain ⟨T,m,b⟩ := V.relate V.omega (C V) (push f (V.env (C V)))
    (fun s => ∃ x y, V.mem x (s 3) ∧ V.atPair (s 2) x y ∧ V.mem (s 0) y ∧
      seesPrefix V r (s 0) x (s 1)) (by
        cases r <;> simp only [seesPrefix,Bool.false_eq_true,false_and,or_false,true_and] <;> int16410)
  refine ⟨T,m,?_⟩
  intro x h n i
  constructor
  · intro bit
    obtain ⟨u,g⟩ := seesPrefix.exists V r n x
    exact ⟨u,g,(b _ _ i (g.bound h)).mpr ⟨x,_,h,(p.1.2 _ h).2,bit,g⟩⟩
  rintro ⟨u,a,z⟩
  obtain ⟨y,v,j,t,w,q⟩ := (b _ _ i (a.bound h)).mp z
  change V.atPair f y v at t
  exact (p.2 n i y x j h (q.matched a)).mp (map_at p.1 t ▸ w)

end IU13B2.Dyadic.InternalTree.Loom
