import B2ColumnAssignments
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

open IU13B1.Large
variable {J : V.obj → Prop} {i j Z E G : V.obj}

theorem tallColumns.cutGood (l : tallColumns V B γ J)
    (hj : J j) (r : relativeLast V (sharpMarkedDefBase V B) j U) :
    goodAt V (fun x => V.mem x U) (fun x => J x ∧ V.mem x j) (fun x => x = B) := by
  classical
  obtain ⟨oj,gj⟩ := l.high _ hj
  obtain ⟨tr,bu,sub,_⟩ := sharp_actual_em_history_mark l.bound oj gj r
  obtain ⟨O,C,E,S,fr,_⟩ := sharp_actual_em_cut_frame oj r
  intro i hi n s t a b u v vary φ
  let mask (k : Nat) := u k = B ∧ v k = B
  obtain ⟨c,k,cc,read⟩ := columnSlot.read fr.2 tr bu mask φ
  obtain ⟨z,w,p,q,c₁,c₂,m₁,m₂,e,d₁,d₂⟩ :=
    column_assignments bu (l.high _ hi.1).2 (fun _ h => sub _ (oj.1 _ hi.2 _ h))
      (fun _ h => sub _ h.2) a b vary mask (fun _ => Iff.rfl) k
  exact (read p m₁ u d₁).symm.trans
    ((l.horizontal _ hj _ _ _ _ _ fr _ hi.1 hi.2 _ (emCompiler_sharp_tag_natural _ _)
      _ _ c₁ c₂ p q m₁ m₂ e c cc).trans (read q m₂ v d₂))

theorem tallColumns.ground (l : tallColumns V B γ J) : groundGood V B J := by
  refine sharp_actual_em_receiver_chain l.cap l.bound (fun _ h => (l.high _ h).1)
    (fun _ h => (l.high _ h).2) l.length (fun _ h => l.limit h) ?_
    (fun _ _ a b => l.cutGood a b)
  intro i j U W x y m u w
  exact (l.vertical.pairwise x y m (l.high _ x).1 (l.high _ y).1 u w).2

end IU13B2.Dyadic.InternalTree.Loom
