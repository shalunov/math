import IU882Locality
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Direct
universe u
variable {M : Model.{u}}
open Machine
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {Γ : Type u} {A : Ctx M Γ} {a b : Γ → Real M} {i j k : Γ → N M}

variable {x y : Real M} {p l : N M} {F : M.obj}

theorem opUse {n r : N M} {f : Fn M} (h : Row (bit x) F n r f)
    (d : ∀ j, j < n → Fixed x p l F j) (t : N M) :
    Use x p l fun z G => f t = op z G r t := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨a,rfl,rfl⟩|
    ⟨j,hj,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,h⟩⟩|
    ⟨j,k,hj,hk,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨j,k,m,hj,hk,hm,rfl,rfl⟩ <;>
    simp only [op,lo_cp,hi_cp,oneS,succEq,sn,ite_true,ite_false]
  · exact ⟨S t,fun _ _ u _ => u _ (next t)⟩
  · exact ⟨0,fun _ _ _ _ => rfl⟩
  · exact ⟨0,fun _ _ _ _ => trivial⟩
  · exact d _ hj t
  · exact (d _ hj t).map fun _ _ => congrArg lo
  · exact (d _ hj t).map fun _ _ => congrArg hi
  · apply (smallUse (d _ hj) t (S (f t))).map
    intro z G e
    have w : Smallest (fun i => entry M G j (cp t i) = 0) (f t) := by
      constructor
      · dsimp only; rw [← e _ (next _)]
        exact (h t).1
      · intro i l
        dsimp only; rw [← e _ (trans l (next _))]
        exact (h t).2 i l
    exact (pick_spec w (fun _ v => v.eq w)).symm
  · apply ((d _ hk t).both (d _ hj (entry M F k t))).map
    rintro z G ⟨a,b⟩
    rwa [← a]
  · exact ((d _ hj t).both (d _ hk t)).map fun _ _ h => by rw [h.1,h.2]
  · exact loopUse (d _ hj) (d _ hk) t (hi t)
  · apply (((d _ hj t).both (d _ hk t)).both (d _ hm t)).map
    rintro z G ⟨⟨a,b⟩,c⟩
    rw [a,b,c]

theorem finite_use (h : ∀ i, i < lo p → Row (bit x) F i (look p i) (entry M F i))
    (l0 : l < lo p) : Fixed x p l F l := by
  apply byContradiction; intro k
  let P := fun i => i < lo p ∧ ¬ Fixed x p l F i
  have a : D (base M) (fun t => P (asN M t)) := by unfold P Fixed Use entry; locD
  obtain ⟨i,⟨e,b⟩,c⟩ := least a ⟨l,l0,k⟩
  apply b
  intro t
  have u := opUse (p:=p) (l:=l) (h i e) (fun j v =>
    byContradiction (fun w => c j v ⟨trans v e,w⟩)) t
  obtain ⟨n,d⟩ := u
  refine ⟨n,fun z G hz g => ?_⟩
  exact (d _ _ hz g).trans (congrFun (g.2 i e G (fun _ _ => rfl)) t).symm

/-- Only runs with an actual finite use at every output coordinate.
No continuity on the rest of a partial machine's domain is needed. -/
def ComputesAt (x y : Real M) (e : N M) :=
  Gives x y e ∧ ∀ i, ∃ n, ∀ a b : Real M,
    Agree x a n → Gives a b e → bit y i = bit b i

theorem dComputesAt (h : RV A a) (k : RV A b) (t : Num A i) :
    D A fun z => ComputesAt (a z) (b z) (i z) := by
  apply D.and (dGives h k t)
  apply D.allN
  apply D.exN
  apply D.allR
  apply D.allR
  have w := (RV.view (V.last A.up.up)).up
  have o := RV.view (V.last A.up.up.up)
  have r := (Num.norm (V.last A)).up.up.up
  exact (dAgree h.up.up.up.up w (Num.norm (V.last _)).up.up).imp
    ((dGives w o t.up.up.up.up).imp ((k.up.up.up.up.bit.call r).eq (o.bit.call r)))

theorem continuous_cover (h : TLe y x) : ∃ e, ComputesAt x y e := by
  obtain ⟨_,n,k,P,F,_,l,_,a,e⟩ := (degree_order_iff _ _).mp h
  let p := tab n (val M P)
  have t : lo p = n := lo_tab _ _
  have c : ∀ j, j < lo p → Row (bit x) F j (look p j) (entry M F j) := by
    intro j hj
    rw [t] at hj
    rw [show look p j = val M P j from look_tab (fnVal M P) hj]
    exact (a j hj).2
  have d := finite_use c (l:=k) (by rwa [t])
  refine ⟨cp p k,?_,fun i => ?_⟩
  · rw [Gives,lo_cp,hi_cp]
    exact ⟨F,⟨by rwa [t],fun j hj _ u => row_step (c _ hj) u⟩,e.symm⟩
  · obtain ⟨n,h⟩ := d i
    refine ⟨n,fun z y hz g => ?_⟩
    rw [Gives,lo_cp,hi_cp] at g
    obtain ⟨G,u,v⟩ := g
    rw [e,← v]
    exact h _ _ hz u
end IU882.Direct
