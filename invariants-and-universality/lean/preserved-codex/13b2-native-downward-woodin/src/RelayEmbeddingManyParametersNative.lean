import RelayFactorWitnessClosureNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

def paramValue (V : ZFCModel.{0}) (k : Nat) (v : Nat → V.obj) (c : V.obj) :=
  fun i => if i < k then v i else c

private theorem realize_parameters
    {X m c : V.obj} (k : Nat) (v : Nat → V.obj) (hc : V.mem c X)
    (hv : ∀ i, i < k → V.mem (v i) X) :
    ∃ s, V.Map s m X ∧ Emb.Fits V m s (paramValue V k v c) ∧
      ∀ q, V.mem q m → (∀ i, i < k → q ≠ num V i) → V.app s q = c := by
  induction k with
  | zero =>
    obtain ⟨s,m,h⟩ := constant m hc
    exact ⟨s,m,fun i hi => by simpa [paramValue] using h _ hi,fun q hq _ => h _ hq⟩
  | succ k ih =>
    obtain ⟨s,sm,sfits,stail⟩ := ih (fun q hq => hv _ (Nat.lt_succ_of_lt hq))
    obtain ⟨t,tm,stay,new⟩ := change_at (a := num V k) sm (hv _ (Nat.lt_succ_self _))
    refine ⟨t,tm,?_,fun q hq notnum =>
      (stay _ hq (notnum _ (Nat.lt_succ_self _))).symm.trans
        (stail _ hq (fun i hi => notnum _ (Nat.lt_succ_of_lt hi)))⟩
    intro j jm
    by_cases e : j = k
    · subst j
      simpa [paramValue] using new jm
    · have old := (stay _ jm (num_ne V e)).symm.trans (sfits _ jm)
      by_cases lt : j < k
      · simpa [paramValue,lt,Nat.lt_succ_of_lt lt] using old
      · have no : ¬j < k + 1 := fun r => by omega
        simpa [paramValue,lt,no] using old

/-- Transfer a fixed finitary admissible test with any number of
external syntactic parameter slots, while its individual parameters
can be arbitrary internal sets/tuples/codes of the original model. -/
theorem elementary_transfer_parameters
    {X Y j : V.obj} {P : Pred V} (e : Elementary V X Y j) (hp : Adm V P)
    (k : Nat) (v : Nat → V.obj) {c : V.obj} (hc : V.mem c X)
    (hv : ∀ i, i < k → V.mem (v i) X) :
    P X (paramValue V k v c) ↔
      P Y (paramValue V k (fun i => V.app j (v i)) (V.app j c)) := by
  obtain ⟨n,q⟩ := hp
  obtain ⟨U,cu⟩ := V.map_space (num V n) X
  obtain ⟨T,ct⟩ := V.map_space (num V n) Y
  obtain ⟨D,E,d,et,asm⟩ := q n (Nat.le_refl _) X Y U T cu ct
  obtain ⟨s,ms,fs,ls⟩ := realize_parameters k v hc hv (m := num V n)
  obtain ⟨t,mt,ft,lt⟩ := realize_parameters k (fun i => V.app j (v i))
    (e.1.2 _ hc).1 (fun i hi => (e.1.2 _ (hv _ hi)).1) (m := num V n)
  have su := (cu s).mpr ms
  have tt := (ct t).mpr mt
  rw [← d.2 s su _ fs,← et.2 t tt _ ft]
  apply e.2.2 _ (num_mem V n) U T cu ct D E asm s t su tt
  intro i hi
  by_cases occurs : ∃ l, l < k ∧ i = num V l
  · obtain ⟨l,hk,rfl⟩ := occurs
    rw [ft _ hi,fs _ hi]
    simp [paramValue,hk]
  · have lacks l (hk : l < k) : i ≠ num V l := fun e => occurs ⟨l,hk,e⟩
    rw [lt _ hi lacks,ls _ hi lacks]

end IU13B2.Dyadic.InternalTree.Loom
