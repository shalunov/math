import IU891Collision

/-! Reading out actual random positions. J can contain positions from
different target blocks. For a given source block take the least supplying
coordinate for each output that uses the block. Both the active domain
and the graph of the allocation are sets in M, including at nonstandard
lengths. No assumption of simultaneous witnesses is used. -/
open IU16410 IU823FO IU823FO.Machine IU881 Classical
noncomputable section
namespace IU891
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

def param (M : Model.{u}) (a i : M.obj) := view M (read M a i)

structure Outputs (M : Model.{u}) (Y V J B G : M.obj) : Prop where
  parameters : Maps M J (M.power M.omega) B
  projections : Maps M J (arrows M Y (degrees M)) G
  single : ∀ j, M.mem j J → ∀ D, M.sub D (degrees M) →
    (Almost M V (fun y => M.mem (read M (read M G j) y) D) ↔
      Fair M (fun z => M.mem (degree (join (param M B j) z)) D))
  pairs : ∀ j k, M.mem j J → M.mem k J → j ≠ k →
    ∃ L K, Independent M Y V (read M G j) (read M G k) L K (param M B j) (param M B k)

variable {X U S P W I A Y V J B G F i j : M.obj}

theorem parameter_escape (r : Realizes M X U Y V F)
    (s : SourceMarginal M X U S P W I A) (t : Outputs M Y V J B G)
    (hi : M.mem i I) (hj : M.mem j J) (g : Supplies M U S i F (read M G j))
    (bad : ¬ TLe (param M A i) (param M B j)) : Escape (param M B j) := by
  let c := param M A i
  obtain ⟨E,hE⟩ := sep (sourceSpace M P I)
    (belowD (IU823FO.V.const (degree c)) ((secondV (IU823FO.V.root M)).rd (IU823FO.V.const i)))
  have sub : M.sub E (sourceSpace M P I) := fun _ h => ((hE _).mp h).1
  have e : M.mem (pull M X S E) U := by
    apply (s.law E sub).mpr
    refine ⟨P,s.pref.2.1,fun p hp => (fair_true M).mono fun z _ => ?_⟩
    refine (hE _).mpr ⟨in_cross hp (vector_in _ _ _),?_⟩
    rw [snd_pair,vector_get A z hi,below_deg]
    exact join_l _ _
  have a' : Almost M U (fun x => below M (degree c) (read M (second M (read M S x)) i)) :=
    ⟨_,e,fun _ h => ((hE _).mp ((mem_pull _ _ _ _).mp h).2).2⟩
  obtain ⟨D,hD⟩ := sep (degrees M) (belowD (IU823FO.V.const (degree c)) (IU823FO.V.root M))
  have ds : M.sub D (degrees M) := fun _ h => ((hD _).mp h).1
  have aD : Almost M V (fun y => M.mem (read M (read M G j) y) D) := by
    apply descend r (((IU823FO.V.const _).rd (IU823FO.V.root M)).mem (IU823FO.V.const _))
    obtain ⟨T,hT,k⟩ := Almost.both r.source a' g
    refine ⟨T,hT,fun x hx => (hD _).mpr ?_⟩
    have l := below_trans (k x hx).1 (k x hx).2
    refine ⟨?_,l⟩
    obtain ⟨_,w,_,h,_⟩ := l
    exact (mem_degrees _).mpr ⟨w,h⟩
  exact ⟨c,bad,((t.single j hj D ds).mp aD).mono
    (fun _ h => (below_deg _ _).mp ((hD _).mp h).2)⟩

def Uses (M : Model.{u}) (U S I F G j : M.obj) (n : N M) :=
  M.mem n.v I ∧ Supplies M U S n.v F (read M G j)

theorem usesD {f : Γ → M.obj} {n : Γ → N M} (U S I F G : M.obj)
    (a : IU823FO.V C f) (b : Num C n) :
    D C (fun x => Uses M U S I F G (f x) (n x)) := by
  apply D.and (b.v.mem (IU823FO.V.const _))
  apply IU882.dBig
  have y := IU823FO.V.last C
  exact belowD ((secondV ((IU823FO.V.const S).rd y)).rd b.up.v)
    (((IU823FO.V.const G).rd a.up).rd ((IU823FO.V.const F).rd y))

def active (M : Model.{u}) (U S I F G J : M.obj) :=
  IU881.cut M J (fun j => ∃ n, Uses M U S I F G j n)

theorem active_spec (U S I F G J j : M.obj) :
    M.mem j (active M U S I F G J) ↔ M.mem j J ∧ ∃ n, Uses M U S I F G j n :=
  mem_cut _ (D.exN (usesD _ _ _ _ _ (IU823FO.V.root M).up (Num.norm (IU823FO.V.last _)))) _

def chosen (M : Model.{u}) (U S I F G j : M.obj) :=
  pick 0 (Smallest (Uses M U S I F G j))

theorem chosenV (U S I F G : M.obj) :
    Num (base M) (fun j => chosen M U S I F G j) := by
  unfold chosen Smallest
  apply Num.pick
  repeat' first | with_reducible apply usesD | fo2

theorem chosen_spec (hj : M.mem j (active M U S I F G J)) :
    Smallest (Uses M U S I F G j) (chosen M U S I F G j) := by
  obtain ⟨n,h⟩ := least (P:=Uses M U S I F G j)
    (usesD _ _ _ _ _ (IU823FO.V.const _) (Num.norm (IU823FO.V.root M)))
    (((active_spec _ _ _ _ _ _ _).mp hj).2)
  rw [chosen,pick_spec h (fun _ k => k.eq h)]
  exact h

def allocation (M : Model.{u}) (U S I F G J : M.obj) :=
  graphOn M (active M U S I F G J) (fun j => (chosen M U S I F G j).v)

theorem allocation_maps (U S I F G J : M.obj) :
    Maps M (active M U S I F G J) I (allocation M U S I F G J) :=
  maps_graph (chosenV _ _ _ _ _).v (fun _ h => (chosen_spec h).1.1)

theorem allocation_get (hj : M.mem j (active M U S I F G J)) :
    read M (allocation M U S I F G J) j = (chosen M U S I F G j).v :=
  rd_graph (chosenV _ _ _ _ _).v hj

def Correct (M : Model.{u}) (U S I A F J B G : M.obj) :=
  let D := active M U S I F G J
  let σ := allocation M U S I F G J
  Maps M D I σ ∧
    (∀ j, M.mem j D → Supplies M U S (read M σ j) F (read M G j) ∧
      TLe (param M A (read M σ j)) (param M B j)) ∧
    ∀ j k, M.mem j D → M.mem k D → read M σ j = read M σ k → j = k

/-- Exact alternative for all outputs supplied by one fixed random block.
The second branch is a concrete single-oracle failure, not an extra hypothesis. -/
theorem allocation_or_escape (ad : AD M) (r : Realizes M X U Y V F)
    (s : SourceMarginal M X U S P W I A) (t : Outputs M Y V J B G) :
    Correct M U S I A F J B G ∨ ∃ j, M.mem j J ∧ Escape (param M B j) := by
  apply Classical.or_iff_not_imp_right.mpr
  intro no
  refine ⟨allocation_maps _ _ _ _ _ _,?_,?_⟩
  · intro j hj
    have jJ := ((active_spec _ _ _ _ _ _ _).mp hj).1
    rw [allocation_get hj]
    obtain ⟨hi,g⟩ := (chosen_spec hj).1
    exact ⟨g,Classical.byContradiction fun bad =>
      no ⟨j,jJ,parameter_escape r s t hi jJ g bad⟩⟩
  · intro j k hj hk e
    apply Classical.byContradiction
    intro ne
    have jJ := ((active_spec _ _ _ _ _ _ _).mp hj).1
    have kJ := ((active_spec _ _ _ _ _ _ _).mp hk).1
    obtain ⟨L,K,pair⟩ := t.pairs j k jJ kJ ne
    rw [allocation_get hj,allocation_get hk] at e
    obtain ⟨hi,g⟩ := (chosen_spec hj).1
    have h := (chosen_spec hk).1.2
    rw [← e] at h
    exact no ⟨k,kJ,collision_escape ad r s hi pair g h⟩

end IU891
