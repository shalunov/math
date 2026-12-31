import CohenCut.Generic
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenCut
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}
open CohenAssembly
variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}
variable {T₀ Q₀ : Real M → Prop} {F : N M → Real M → Prop}
open Consumer

theorem conullD (u : RV C X) (v : RV C Y) :
    D C (fun z => conull (X z) (Y z)) := by
  apply D.exR
  let E := RV.view (IU823FO.V.last C)
  apply (smallD E).and
  apply D.allR
  let r := RV.view (IU823FO.V.last C.up)
  apply (allOpenD E.up r).neg.imp
  apply D.allR
  apply D.allR
  let a := (RV.view (IU823FO.V.last C.up.up)).up
  let b := RV.view (IU823FO.V.last C.up.up.up)
  let j := jumpD (jumpD a)
  let y := u.up.up.up.up.join v.up.up.up.up
  let x := y.join r.up.up
  exact (D.TLe a x).imp ((D.TLe b x).imp ((mlD j b).imp
    ((D.TLe y (a.join b)).imp (D.TLe v.up.up.up.up (j.join u.up.up.up.up)))))

def baseAt (A x : Real M) (i : N M) := join A (splice x (Listing.blank M) i)

theorem baseD (A : Real M) (u : RV C X) (i : Num C I) :
    RV C (fun z => baseAt A (X z) (I z)) :=
  (RV.const A).join (spliceD u (RV.const _) i)

def good (A : Real M) (i : N M) (x : Real M) :=
  OneGeneric (baseAt A x i) (column x i) ∧ conull (baseAt A x i) (column x i)

theorem goodD (A : Real M) : ChoiceDef M (good A) := by
  intro Γ C I X i x
  have a := baseD A x i
  have b := columnD x i
  exact (genericD a b).and (conullD a b)

/-- A single array works for every internal column. -/
theorem good_array (ad : AD M) (A : Real M) :
    ∃ x, ∀ i, good A i x := by
  have s (i : N M) : residual (good A i) := by
    apply residual_columns ad (fun x => goodD A (Num.const i) x) i
    intro x
    have h : residual (conull (baseAt A x i)) := hidden_base ad _
    apply ((generic_residual _).and h).map
    intro z g
    simpa only [good,baseAt,splice_over,splice_same] using g
  obtain ⟨x,_,v⟩ := point_at (residual_all ad (goodD A) s) 0
  exact ⟨x,v⟩

theorem column_le (i : N M) (x : Real M) : TLe (column x i) x :=
  ((Computes.self (bitIn x)).ap ((kon i).pair ident)).cong (fun j => (column_bit x i j).symm)

theorem splice_le (i : N M) (u : TLe x y) (v : TLe r y) : TLe (splice x r i) y :=
  ((Check.eq ident.left (kon i)).choose (Computes.ap v ident.right) u).cong
    (fun j => (splice_bit _ _ _ j).symm)

theorem base_le (A x : Real M) (i : N M) : TLe (baseAt A x i) (join A x) :=
  joins (TLe.refl _) (splice_le i (TLe.refl _) (null_le _))

theorem rebuild (A x : Real M) (i : N M) :
    degree (join (baseAt A x i) (column x i)) = degree (join A x) := by
  let b := baseAt A x i
  have u := join_l b (column x i)
  have r := join_r b (column x i)
  refine (degree_eq _ _).mpr ⟨join_le (base_le _ _ _) ((column_le _ _).trans (join_r _ _)),
    join_le ((join_l _ _).trans u) ?_⟩
  have q := splice_le i ((join_r A (splice x (Listing.blank M) i)).trans u) r
  rw [splice_over,splice_self] at q
  exact q

theorem together (A x : Real M) (u : i ≠ j) :
    degree (join (baseAt A x i) (baseAt A x j)) = degree (join A x) := by
  refine (degree_eq _ _).mpr ⟨join_le (base_le _ _ _) (base_le _ _ _),?_⟩
  have q := (column_le i _).trans (join_r A (splice x (Listing.blank M) j))
  rw [splice_other _ _ u] at q
  exact ((degree_eq _ _).mp (rebuild A x i)).2.trans (joins (TLe.refl _) q)

theorem bases_coded (A x : Real M) :
    ∃ H : M.obj, ∀ i, entry M H i = baseAt A x i := by
  have b := baseD A (RV.const x) (Num.norm (IU823FO.V.root M))
  obtain ⟨H,h⟩ := seq_exists M (f:=fun i => graphOf (bit (baseAt A x i))) b.bit.graph
  refine ⟨H,fun i => ?_⟩
  rw [entry,IU821FO.row,h,(bitIn _).graph.fun_eq,tape_id]

end CohenCut
