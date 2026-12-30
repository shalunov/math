import SharpActualEMOmegaHull
import SharpActualEMMountClosure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J : V.obj}

private def emHCIff (p r : Formula) : Formula := emAnd (.imp p r) (.imp r p)

private theorem emHCExSat (U : V.obj) (v : Nat → V.obj) (p : Formula) :
    sharpClassSat V.mem (fun z => V.mem z U) v (emEx p) ↔
      ∃ x, V.mem x U ∧ sharpClassSat V.mem (fun z => V.mem z U) (push x v) p := by
  change (¬ ∀ x, V.mem x U → ¬ sharpClassSat V.mem (fun z => V.mem z U) (push x v) p) ↔ _
  exact ⟨fun h => Classical.byContradiction fun k => h fun x xu e => k ⟨x,xu,e⟩,
    fun ⟨x,xu,e⟩ h => h x xu e⟩

private theorem emHCAndSat (U : V.obj) (v : Nat → V.obj) (p r : Formula) :
    sharpClassSat V.mem (fun z => V.mem z U) v (emAnd p r) ↔
      sharpClassSat V.mem (fun z => V.mem z U) v p ∧
      sharpClassSat V.mem (fun z => V.mem z U) v r := by
  classical
  simp only [emAnd,sharpClassSat,imp_false,not_imp,Classical.not_not]

/-- Equality to a prescribed member of U can be read by comparing
membership on U alone. Both directions use transitivity. -/
private theorem emHCExt (tr : V.isTrans U) (v : Nat → V.obj) (i : Nat)
    (f : Formula) {x : V.obj} (vu : V.mem (v i) U) (xu : V.mem x U)
    (row : ∀ z, V.mem z U →
      (sharpClassSat V.mem (fun u => V.mem u U) (push z v) f ↔ V.mem z x)) :
    sharpClassSat V.mem (fun u => V.mem u U) v (.all (emHCIff (.mem 0 (i+1)) f)) ↔ v i = x := by
  change (∀ z, V.mem z U → sharpClassSat V.mem (fun u => V.mem u U) (push z v)
    (emAnd _ _)) ↔ _
  simp only [emHCAndSat,sharpClassSat,push]
  constructor
  · intro h
    apply V.laws.ext
    intro z
    constructor
    · intro zv
      have zu := tr _ vu _ zv
      exact (row z zu).mp ((h z zu).1 zv)
    · intro zx
      have zu := tr _ xu _ zx
      exact (h z zu).2 ((row z zu).mpr zx)
  · intro eq z zu
    rw [eq]
    exact ⟨(row z zu).mpr,(row z zu).mp⟩

private def emHCPair (i j k : Nat) : Formula :=
  .all (emHCIff (.mem 0 (i+1)) (.imp (.imp (.eq 0 (j+1)) .bot) (.eq 0 (k+1))))

private theorem emHCPairSat (tr : V.isTrans U) (uc : SharpEMMountClosure V U)
    (v : Nat → V.obj) (i j k : Nat) (iu : V.mem (v i) U)
    (ju : V.mem (v j) U) (ku : V.mem (v k) U) :
    sharpClassSat V.mem (fun u => V.mem u U) v (emHCPair i j k) ↔
      v i = V.pair (v j) (v k) := by
  unfold emHCPair
  refine emHCExt tr v i _ iu (uc.pair _ _ ju ku) ?_
  intro z _
  rw [V.laws.pair_spec]
  change ((z ≠ v j) → z = v k) ↔ _
  constructor
  · intro h
    by_cases e : z = v j
    · exact .inl e
    · exact .inr (h e)
  · exact fun h ne => h.elim (fun e => (ne e).elim) id

private def emHCOrdered (i j k : Nat) : Formula :=
  emEx (emEx (emAnd (emHCPair 1 (j+2) (j+2))
    (emAnd (emHCPair 0 (j+2) (k+2)) (emHCPair (i+2) 1 0))))

private theorem emHCOrderedSat (tr : V.isTrans U) (uc : SharpEMMountClosure V U)
    (v : Nat → V.obj) (i j k : Nat) (iu : V.mem (v i) U)
    (ju : V.mem (v j) U) (ku : V.mem (v k) U) :
    sharpClassSat V.mem (fun u => V.mem u U) v (emHCOrdered i j k) ↔
      v i = V.ordered (v j) (v k) := by
  unfold emHCOrdered
  simp only [emHCExSat,emHCAndSat]
  have read (a b : V.obj) (au : V.mem a U) (bu : V.mem b U) :=
    and_congr (emHCPairSat tr uc (push b (push a v)) 1 (j+2) (j+2) au ju ju)
      (and_congr (emHCPairSat tr uc (push b (push a v)) 0 (j+2) (k+2) bu ju ku)
        (emHCPairSat tr uc (push b (push a v)) (i+2) 1 0 iu au bu))
  constructor
  · rintro ⟨a,au,b,bu,h⟩
    have eq : a = V.pair (v j) (v j) ∧ b = V.pair (v j) (v k) ∧
        v i = V.pair a b := (read _ _ au bu).mp h
    exact eq.2.2.trans ((congrArg (fun a' => V.pair a' b) eq.1).trans
      (congrArg (V.pair (V.pair (v j) (v j))) eq.2.1))
  · intro h
    have au := uc.pair _ _ ju ju
    have bu := uc.pair _ _ ju ku
    exact ⟨_,au,_,bu,(read _ _ au bu).mpr ⟨rfl,rfl,h⟩⟩

private def emHCUnion : Formula :=
  .all (emHCIff (.mem 0 1) (emEx (emAnd (.mem 0 3) (.mem 1 0))))

private theorem emHCUnionSat (tr : V.isTrans U) (uc : SharpEMMountClosure V U)
    {x y : V.obj} (xu : V.mem x U) (yu : V.mem y U) :
    sharpClassSat V.mem (fun u => V.mem u U) (push y (V.env x)) emHCUnion ↔
      y = V.sUnion x := by
  unfold emHCUnion
  refine emHCExt tr (push y (V.env x)) 0 _ yu (uc.sUnion _ xu) ?_
  intro z _
  rw [V.laws.union_spec,emHCExSat]
  simp only [emHCAndSat,sharpClassSat,push,env]
  exact ⟨fun ⟨a,_,ax,za⟩ => ⟨a,ax,za⟩,fun ⟨a,ax,za⟩ => ⟨a,tr _ xu _ ax,ax,za⟩⟩

/-- With slots L, b, omega, empty, test membership in the graph
constant at the empty set on the part of omega outside b. -/
private def emHCTail : Formula :=
  .all (emHCIff (.mem 0 1)
    (emEx (emAnd (.mem 0 4) (emAnd (.imp (.mem 0 3) .bot) (emHCOrdered 1 0 5)))))

private theorem emHCTailSat (tr : V.isTrans U) (uc : SharpEMMountClosure V U)
    (wu : V.mem V.omega U) {b L y : V.obj} (lu : V.mem L U) (yu : V.mem y U)
    (rl : ∀ z, V.mem z L ↔ ∃ i, V.mem i V.omega ∧ ¬ V.mem i b ∧ z = V.ordered i V.empty) :
    sharpClassSat V.mem (fun u => V.mem u U)
      (push y (push b (push V.omega (V.env V.empty)))) emHCTail ↔ y = L := by
  let v := push y (push b (push V.omega (V.env V.empty)))
  have eu := tr _ wu _ V.laws.infinity.1.1
  unfold emHCTail
  refine emHCExt tr v 0 _ yu lu ?_
  intro z zu
  rw [rl,emHCExSat]
  simp only [emHCAndSat]
  constructor
  · rintro ⟨i,iu,iw,nb,h⟩
    exact ⟨i,iw,nb,(emHCOrderedSat tr uc (push i (push z v)) 1 0 5 zu iu eu).mp h⟩
  · rintro ⟨i,iw,nb,h⟩
    have iu := tr _ wu _ iw
    exact ⟨i,iu,iw,nb,(emHCOrderedSat tr uc (push i (push z v)) 1 0 5 zu iu eu).mpr h⟩

/-- The hull from the realization already contains each required
operation. The parameters for the padded tails are the model's actual
naturals, which all belong to the hull by internal induction. -/
theorem sharp_actual_em_hull_closure
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J)
    (tr : V.isTrans U) (wu : V.mem V.omega U) (uc : SharpEMMountClosure V U) :
    SharpEMMountClosure V H := by
  obtain ⟨wh,eh,sub,_⟩ := sharp_actual_em_omega_hull q tr wu
  constructor
  · intro x y xh yh
    let v := push x (V.env y)
    have vh (n : Nat) : V.mem (v n) H := by
      cases n
      · exact xh
      · exact yh
    have xu := q.hull.inside _ xh
    have yu := q.hull.inside _ yh
    have read (z : V.obj) (zu : V.mem z U) :
        sharpClassSat V.mem (fun u => V.mem u U) (push z v) (emHCPair 0 1 2) ↔
          z = V.pair x y := emHCPairSat tr uc (push z v) 0 1 2 zu xu yu
    have pu := uc.pair _ _ xu yu
    exact sharp_actual_em_unique_into_hull q v vh (emHCPair 0 1 2) pu
      ((read _ pu).mpr rfl) (fun z zu => (read z zu).mp)
  · intro x xh
    have xu := q.hull.inside _ xh
    have uu := uc.sUnion _ xu
    exact sharp_actual_em_unique_into_hull q (V.env x) (fun _ => xh) emHCUnion uu
      ((emHCUnionSat tr uc xu uu).mpr rfl) (fun z zu => (emHCUnionSat tr uc xu zu).mp)
  · intro b bw
    obtain ⟨L,lu,rl⟩ := uc.tail b bw
    let v := push b (push V.omega (V.env V.empty))
    have vh (n : Nat) : V.mem (v n) H := by
      rcases n with _|_|n
      · exact sub _ bw
      · exact wh
      · exact eh
    have lh := sharp_actual_em_unique_into_hull q v vh emHCTail lu
      ((emHCTailSat tr uc wu lu lu rl).mpr rfl)
      (fun y yu => (emHCTailSat tr uc wu lu yu rl).mp)
    exact ⟨L,lh,rl⟩

end IU13B2.Dyadic.InternalTree.Loom
