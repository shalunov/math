import IU882Machine
open IU16410 IU823FO Classical
noncomputable section
namespace IU882
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open Machine
theorem row_step {x : Real M} {B F : M.obj} {n r : N M} {f : Fn M}
    (h : Row (bit x) B n r f)
    (e : ∀ j, j < n → entry M B j = entry M F j) : f = op x F r := by
  rw [row_op h]
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨a,rfl,_⟩|
    ⟨j,hj,⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩⟩|
    ⟨j,k,hj,hk,⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩⟩|⟨j,k,l,hj,hk,hl,rfl,_⟩ <;>
    simp only [op,lo_cp,hi_cp,oneS,succEq,sn,ite_true,ite_false]
  all_goals rw [e j hj]
  all_goals rw [e k hk]
  all_goals rw [e l hl]

/-- A uniform internal enumeration suffices here. We only need a cover
of the computable tapes by single-valued partial functions. -/
def Cert (x : Real M) (p k : N M) (F : M.obj) :=
  k < lo p ∧ ∀ i, i < lo p → ∀ G,
    (∀ j, j < i → entry M F j = entry M G j) → entry M F i = op x G (look p i)

def Gives (x y : Real M) (n : N M) :=
  ∃ F, Cert x (lo n) (hi n) F ∧ entry M F (hi n) = bit y

variable {Γ : Type u} {A : Ctx M Γ} {x y : Γ → Real M} {i j : Γ → N M} {f : Γ → M.obj}

theorem fnEq {s t : Γ → Fn M} (a : FnV A s) (b : FnV A t) :
    D A (fun x => s x = t x) :=
  D.fnEq (Num.eq a b)

theorem dCert (a : RV A x) (b : Num A i) (c : Num A j) (d : V A f) :
    D A (fun t => Cert (x t) (i t) (j t) (f t)) := by
  apply D.and (c.lt b.lo)
  apply D.allN
  have n := Num.norm (V.last A)
  apply D.imp (n.lt b.lo.up)
  apply D.all
  apply D.imp
  · apply D.allN
    have l := Num.norm (V.last A.up.up)
    exact (l.lt n.up.up).imp (fnEq (dEntry d.up.up.up l) (dEntry (V.last _).up l))
  · exact fnEq (dEntry d.up.up n.up) (dOp a.up.up (V.last _) (b.up.up.look n.up))

theorem dGives (a : RV A x) (b : RV A y) (c : Num A i) :
    D A (fun t => Gives (x t) (y t) (i t)) := by
  apply D.ex
  exact (dCert a.up c.up.lo c.up.hi (V.last _)).and (fnEq (dEntry (V.last _) c.up.hi) b.up.bit)

theorem gives_unique {x y z : Real M} {i : N M} (h : Gives x y i) (k : Gives x z i) :
    y = z := by
  obtain ⟨F,⟨hn,hf⟩,u⟩ := h
  obtain ⟨G,⟨_,hg⟩,v⟩ := k
  let P := fun j => j < lo (lo i) ∧ entry M F j ≠ entry M G j
  have a : D (base M) (fun t => P (asN M t)) := by
    have l := Num.norm (V.root M)
    exact (l.lt (Num.const _)).and (fnEq (dEntry (V.const F) l) (dEntry (V.const G) l)).neg
  apply Real.by_bit
  rw [← u,← v]
  suffices entry M F (hi i) = entry M G (hi i) from congrFun this
  by_cases e : entry M F (hi i) = entry M G (hi i)
  · exact e
  obtain ⟨j,⟨l,m⟩,t⟩ := least a ⟨hi i,hn,e⟩
  have prior (r) (rj : r < j) : entry M F r = entry M G r :=
    byContradiction fun n => t r rj ⟨trans rj l,n⟩
  exact (m ((hf _ l G prior).trans (hg _ l G (fun _ _ => rfl)).symm)).elim

theorem codes_cover {x y : Real M} (h : TLe y x) : ∃ i, Gives x y i := by
  obtain ⟨_,n,k,P,F,_,l,_,a,e⟩ := (degree_order_iff _ _).mp h
  let p := tab n (val M P)
  refine ⟨cp p k,?_⟩
  rw [Gives,lo_cp,hi_cp]
  refine ⟨F,⟨by rwa [show lo p = n from lo_tab _ _],?_⟩,e.symm⟩
  intro i hi G t
  rw [show lo p = n from lo_tab _ _] at hi
  rw [show look p i = val M P i from look_tab (fnVal M P) hi]
  exact row_step (a i hi).2 t

/-- Diagonalize inside M by pure membership separation. -/
theorem escape (x : Real M) : ∃ y : Real M, ¬ TLe y x := by
  let P := fun z => ∃ y : Real M, Gives x y (asN M z) ∧ ¬ M.mem z y.v
  have d : D (base M) P := by
    apply D.exR
    have a := RV.view (V.last (base M))
    exact (dGives (RV.const x) a (Num.norm (V.root M).up)).and (((V.root M).up.mem a.v).neg)
  obtain ⟨s,e⟩ := sep M.omega d
  let r : Real M := ⟨s,fun z h => ((e z).mp h).1⟩
  refine ⟨r,fun h => ?_⟩
  obtain ⟨i,k⟩ := codes_cover h
  have eq : M.mem i.v r.v ↔ ∃ y : Real M, Gives x y i ∧ ¬ M.mem i.v y.v := by
    change M.mem i.v s ↔ _
    rw [e,and_iff_right i.ok]
    unfold P; rw [asN_v]
  have no : ¬ M.mem i.v r.v := by
    intro a
    obtain ⟨y,b,c⟩ := eq.mp a
    exact c (gives_unique k b ▸ a)
  exact no (eq.mpr ⟨r,k,no⟩)
end IU882
