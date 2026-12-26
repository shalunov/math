import IU1772Readout
import IU1772Preservation
/-! One common interpretation, with a ground set of all scales and selections. The membership formula for the entire display has the same meaning at the actual filter and on the represented names. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)


variable {N D L V S J : ZFSet.{u}} (U : Space N)
include U in
theorem Space.scales (hd : D ∈ N) (hl : L ∈ N) :
    ∃ R ∈ N, ∀ v, v ∈ R ↔ v ∈ N ∧ Scale N D L v := by
  obtain ⟨Q,hq,e⟩ := U.sequences hd hl
  have hv := two hd hl
  exact U.restrict hq hv (Test.Scale U (parameter hv 0) (parameter hv 1) input)
    (fun z hz h => (e _).mpr ⟨hz,h.1.1⟩)

structure Hyp (N D L : ZFSet.{u}) : Prop where
  gch : ∀ r ∈ N, Infinite N r → GCHAt N r
  index : D ∈ N
  bound : L ∈ N
  singular : Singular N L
  cf : Cof N L D

structure Roster (N D L R A : ZFSet.{u}) : Prop where
  rows : R ∈ N ∧ ∀ v, v ∈ R ↔ v ∈ N ∧ Scale N D L v
  choices : Pow N D A

include U in
theorem Space.roster (hd : D ∈ N) (hl : L ∈ N) : ∃ R A, Roster N D L R A := by
  obtain ⟨R,hR,r⟩ := U.scales hd hl
  obtain ⟨A,a⟩ := U.power hd
  exact ⟨R,A,⟨hR,r⟩,a⟩

variable {Q : Type u} [Preorder Q] {T : Stage Q}
    {G : Set T.forcing.Conditions} (hG : Generic T.forcing G) (B : GroundZF T.M)

def nameOf (a : Code T.forcing) : Stage.Domain hG :=
  (Stage.read_surj B.basic hG (a.mem G)).choose

theorem nameOf_read (a : Code T.forcing) :
    Stage.read hG (nameOf hG B a) = a.get G :=
  (Stage.read_surj B.basic hG (a.mem G)).choose_spec

def atNames (a : Nat → Code T.forcing) : Nat → Stage.Domain hG := fun i => nameOf hG B (a i)

def readCodes (d v j : Code T.forcing) : Nat → Code T.forcing :=
  push d (push v (fun _ => j))

theorem interpreted (a : Nat → Code T.forcing) (φ : Sentence) :
    Local hG (atNames hG B a) φ ↔ Holds (extension T.forcing G) (fun i => (a i).get G) φ := by
  rw [local_truth hG B.basic]
  simp only [atNames,nameOf_read]

theorem minimum_matches (r t : Code T.forcing) (k : Kind) :
    let φ := minCode (ground_space T.forcing B) k
    let m := Minimum (extension T.forcing G) k (r.get G) (t.get G)
    (Local hG (atNames hG B (readCodes r t t)) φ ↔ m) ∧
    (m ↔ ∃ p ∈ G, Force T.forcing p (Code.args r t) φ) := by
  refine ⟨(interpreted hG B _ _).trans ?_,forced_minimum B hG k r t⟩
  exact min_spec _ (generic_space B hG) k (v := fun i => (readCodes r t t i).get G)
    (fun i => (readCodes r t t i).mem G)

def Match (hd : D ∈ T.M) (hv : V ∈ T.M) (hj : J ∈ T.M) :=
  let d := Code.old B T.forcing hd
  let v := Code.old B T.forcing hv
  let j := Code.old B T.forcing hj
  let φ := displayCode (ground_space T.forcing B)
  (Local hG (atNames hG B (readCodes d v j)) φ ↔ Display (extension T.forcing G) D V J) ∧
  (Display (extension T.forcing G) D V J ↔ ∃ p ∈ G, Force T.forcing p (triple d v j) φ)

theorem display_matches (hd : D ∈ T.M) (hv : V ∈ T.M) (hj : J ∈ T.M) :
    Match hG B hd hv hj := by
  let d := Code.old B T.forcing hd
  let v := Code.old B T.forcing hv
  let j := Code.old B T.forcing hj
  have e := (interpreted hG B (readCodes d v j) (displayCode (ground_space T.forcing B))).trans
    (display_spec _ (generic_space B hG) (v := fun i => (readCodes d v j i).get G)
      (fun i => (readCodes d v j i).mem G))
  have k := forced_display B hG d v j
  change _ ↔ Display _ (d.get G) (v.get G) (j.get G) at e
  have ed : d.get G = D := Code.old_get B hd hG
  have ev : v.get G = V := Code.old_get B hv hG
  have ej : j.get G = J := Code.old_get B hj hG
  rw [ed,ev,ej] at e k
  exact ⟨e,k⟩

def Program (T : Stage Q) (B : GroundZF T.M) (D L : ZFSet.{u}) (h : Hyp T.M D L) :=
  ∃ R A, Roster T.M D L R A ∧
    ∀ V ∈ R, ∀ S ∈ A, ∃ τ η J, Table T.M D L V S τ η J ∧
      ∃ (hv : V ∈ T.M) (hj : J ∈ T.M),
        ∀ {G : Set T.forcing.Conditions} (hG : Generic T.forcing G),
          Match hG B h.index hv hj

theorem program (h : Hyp T.M D L) : Program T B D L h := by
  have W := ground_space T.forcing B
  obtain ⟨R,A,d⟩ := W.roster h.index h.bound
  refine ⟨R,A,d,?_⟩
  intro v hv s hs
  obtain ⟨vm,row⟩ := (d.rows.2 v).mp hv
  have sm := ((d.choices.2 s).mp hs).1
  obtain ⟨τ,η,j,t⟩ := W.tables h.index h.bound h.singular.1.1.1 vm row.1 sm
  exact ⟨τ,η,j,t,vm,t.selected.1,fun {_} hG => display_matches hG B h.index vm t.selected.1⟩

end MixedBV.Ground.Relative
end
