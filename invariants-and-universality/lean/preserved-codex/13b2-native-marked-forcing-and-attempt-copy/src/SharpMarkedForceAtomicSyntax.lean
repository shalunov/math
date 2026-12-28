import SharpMarkedForceSyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {B : V.obj}

def sharpSafeSlots (C P L J U : Nat) : Nat → Nat
  | 0 => C | 1 => P | 2 => L | 3 => J | _ => U

def sharpFSafeCert (C P L J U : Nat) : Formula :=
  ((SharpBoundedFormula.allMem 0 sharpBPruneFate).rename
    (sharpSafeSlots C P L J U)).compile

theorem sharp_sat_safe_cert (M : Presentation O) (s : Nat → V.obj) (C P L J U : Nat)
    {R : V.obj} (sc : ∀ n, sharpLiteralConstructible V B (s n))
    (pp : s P = M.carrier) (ll : s L = M.edges)
    (pairs : V.Product (s U) (s U) (s J)) (rows : V.Product M.carrier (s J) R)
    (stock : sharpNameStock (O := O) (s U)) (cr : V.sub (s C) R) :
    sharpSat V B s (sharpFSafeCert C P L J U) ↔ Certificate O (s C) := by
  unfold sharpFSafeCert
  have eq : s ∘ sharpSafeSlots C P L J U = sharpPruneFrame M (s C) (s J) (s U) := by
    unfold sharpPruneFrame; rw [← pp,← ll]; funext n; rcases n with _|_|_|_|n <;> rfl
  rw [sharp_sat_bounded _ _ sc,SharpBoundedFormula.rename_sat,eq]
  exact sharp_bsafe_cert M pairs rows stock cr

def sharpFSubset (a b : Nat) : Formula :=
  (SharpBoundedFormula.allMem a (.mem 0 (b+1))).compile

theorem sharp_sat_subset (s : Nat → V.obj) (a b : Nat) (sc : ∀ n, sharpLiteralConstructible V B (s n)) :
    sharpSat V B s (sharpFSubset a b) ↔ V.sub (s a) (s b) :=
  sharp_sat_bounded _ _ sc

def sharpFAtomicEq : Formula :=
  sharpFEx (sharpFEx (sharpFEx (sharpFEx
    (sharpFAnd (sharpFTrans 3) (sharpFAnd (.mem 5 3) (sharpFAnd (.mem 6 3)
      (sharpFAnd (sharpFProduct 3 3 2) (sharpFAnd (sharpFProduct 7 2 1)
        (sharpFAnd (sharpFSubset 0 1) (sharpFAnd (sharpFSafeCert 0 7 8 2 3)
          (sharpBTaggedRow 2 0 4 5 6).compile))))))))))

theorem sharp_sat_atomic_eq (M : Presentation O) (s : Nat → V.obj)
    (sc : ∀ n, sharpLiteralConstructible V B (s n))
    (pp : s 3 = M.carrier) (ll : s 4 = M.edges) (pv : O.valid (s 0)) :
    sharpSat V B s sharpFAtomicEq ↔ Matches O (s 0) (s 1) (s 2) := by
  unfold sharpFAtomicEq
  have core (U J R K : V.obj)
      (uc : sharpLiteralConstructible V B U) (jc : sharpLiteralConstructible V B J)
      (rc : sharpLiteralConstructible V B R) (kc : sharpLiteralConstructible V B K) :
      sharpSat V B (push K (push R (push J (push U s))))
        (sharpFAnd (sharpFTrans 3) (sharpFAnd (.mem 5 3) (sharpFAnd (.mem 6 3)
          (sharpFAnd (sharpFProduct 3 3 2) (sharpFAnd (sharpFProduct 7 2 1)
            (sharpFAnd (sharpFSubset 0 1) (sharpFAnd (sharpFSafeCert 0 7 8 2 3)
              (sharpBTaggedRow 2 0 4 5 6).compile))))))) ↔
      V.isTrans U ∧ V.mem (s 1) U ∧ V.mem (s 2) U ∧ V.Product U U J ∧
        V.Product M.carrier J R ∧ V.sub K R ∧ Certificate O K ∧ Triples O K (s 0) (s 1) (s 2) := by
    let a := push K (push R (push J (push U s)))
    have ac (n : Nat) : sharpLiteralConstructible V B (a n) := by
      rcases n with _|_|_|_|n
      · exact kc
      · exact rc
      · exact jc
      · exact uc
      · exact sc n
    simp only [sharp_sat_and]
    rw [sharp_sat_trans _ _ ac,sharp_sat_product _ _ _ _ ac,sharp_sat_product _ _ _ _ ac,
      sharp_sat_subset _ _ _ ac]
    change (V.isTrans U ∧ V.mem (s 1) U ∧ V.mem (s 2) U ∧ V.Product U U J ∧
      V.Product (s 3) J R ∧ V.sub K R ∧ sharpSat V B a (sharpFSafeCert 0 7 8 2 3) ∧
      sharpSat V B a (sharpBTaggedRow 2 0 4 5 6).compile) ↔ _
    rw [pp]
    refine and_congr_right fun tr => and_congr_right fun xu => and_congr_right fun yu =>
      and_congr_right fun pairs => and_congr_right fun rows => and_congr_right fun kr => ?_
    exact and_congr (sharp_sat_safe_cert M a 0 7 8 2 3 ac pp ll pairs rows
      (sharp_name_stock_of_transitive tr) kr)
      ((sharp_sat_bounded a _ ac).trans
        ((sharp_btagged_row_sat a 2 0 4 5 6 pairs xu yu).trans
          ⟨fun h => ⟨pv,h⟩,And.right⟩))
  constructor
  · intro h
    simp only [sharp_sat_exist] at h
    obtain ⟨U,uc,J,jc,R,rc,K,kc,h⟩ := h
    obtain ⟨_,_,_,_,_,_,kh,t⟩ := (core U J R K uc jc rc kc).mp h
    exact Matches.coded ⟨pv,pv,O.refl _ pv⟩ kh t
  · intro h
    have pc : sharpLiteralConstructible V B M.carrier := pp ▸ sc 3
    have lc : sharpLiteralConstructible V B M.edges := ll ▸ sc 4
    obtain ⟨a,U,oa,u,xu,yu⟩ := sharp_marked_two_members (sc 1) (sc 2)
    have tr := sharp_marked_stage_transitive oa u
    have uc := sharp_marked_stage_is_member oa u
    obtain ⟨J,jc,pairs⟩ := sharp_marked_actual_product uc uc
    obtain ⟨R,rc,rows⟩ := sharp_marked_actual_product pc jc
    obtain ⟨K,kc,ks,kh,maxi⟩ := sharp_marked_greatest_internal_certificate M pc lc rc jc uc pairs rows
      (sharp_name_stock_of_transitive tr)
    obtain ⟨C,cert,t⟩ := sharp_matches_normalizes M pv h
    have kt := sharp_ambient_certificate_reflects M uc pc kc ks kh maxi pairs rows tr cert xu yu t
    simp only [sharp_sat_exist]
    exact ⟨U,uc,J,jc,R,rc,K,kc,(core U J R K uc jc rc kc).mpr ⟨tr,xu,yu,pairs,rows,ks,kh,kt⟩⟩

def sharpFAtomicMem : Formula :=
  sharpFEx (sharpFAnd (sharpBNameEntry 4 5 1 0 3).compile
    (sharpRename (sharpPruneForwardSlots 1 2 0 4 5 0 0 0) sharpFAtomicEq))

theorem sharp_sat_atomic_mem (M : Presentation O) (s : Nat → V.obj)
    (sc : ∀ n, sharpLiteralConstructible V B (s n))
    (pp : s 3 = M.carrier) (ll : s 4 = M.edges) (pv : O.valid (s 0)) :
    sharpSat V B s sharpFAtomicMem ↔ InName O (s 0) (s 1) (s 2) := by
  unfold sharpFAtomicMem
  rw [sharp_sat_exist]
  have mem (b : V.obj) (bc : sharpLiteralConstructible V B b) :
      sharpSat V B (push b s) (sharpFAnd (sharpBNameEntry 4 5 1 0 3).compile
        (sharpRename (sharpPruneForwardSlots 1 2 0 4 5 0 0 0) sharpFAtomicEq)) ↔
        IU11121.Forcing.Entry O (s 0) b (s 2) ∧ Matches O (s 0) (s 1) b := by
    let w := push b s
    have wc (n : Nat) : sharpLiteralConstructible V B (w n) := by cases n with | zero => exact bc | succ n => exact sc n
    have rel := sharp_class_rename V.mem (sharpLiteralConstructible V B) sharpFAtomicEq
      (sharpPruneForwardSlots 1 2 0 4 5 0 0 0) w
    rw [sharp_sat_and]
    exact and_congr ((sharp_sat_bounded w _ wc).trans (sharp_bname_entry_sat M w 4 5 1 0 3 pp ll))
      (rel.trans (sharp_sat_atomic_eq M _ (fun n => wc _) pp ll pv))
  constructor
  · rintro ⟨b,bc,h⟩
    exact ⟨b,(mem b bc).mp h⟩
  · rintro ⟨b,e,h⟩
    have bc := (sharp_marked_entry_witness (sc 2) e).1
    exact ⟨b,bc,(mem b bc).mpr ⟨e,h⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
