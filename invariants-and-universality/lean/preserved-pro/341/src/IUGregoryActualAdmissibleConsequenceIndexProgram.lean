import IUGregoryActualAdmissibleConsequenceDynamicPacket
import Mathlib.Tactic.FinCases

open Function

namespace InvariantsUniversality.GregoryFragment
namespace DeltaFormula
open AdmissibleHenkin

/-- The two witness coordinates of the indexed program are uniform;
the former is unused, and the latter is the one actual bounded
proof/mark/transport/support packet. -/
def actualConsequenceIndexF (A T : DeltaFormula 5) : DeltaFormula 5 :=
  bindActualPair 1 fun up omega cert =>
    bindPairedRawRegisterBlockF 0 16 omega cert ![omega,up 0,up 2,up 4]
      ((rawPackedConsequenceF A T 0 1 2 3) (Fin.natAdd 4))

theorem actual_consequence_fixed_register_unique
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ} (H : OmegaStandard E nums omega)
    {n graph : ℕ} {fixed : Fin n→ℕ}
    (exactGraph : ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val) fixed graph)
    (i : Fin n) {y : ℕ} (read : RawRunValue (rawMem E) graph (nums i.val) y) :
    y=fixed i := by
  obtain ⟨p,hp,read⟩ := read
  obtain ⟨j,hj⟩ := exactGraph.2 p hp
  obtain ⟨hi,hy⟩ := read.components_unique hj
  have eq : i=j := Fin.ext (H.nat_injective hi)
  exact hy.trans (congrArg fixed eq.symm)

theorem realize_actualConsequenceIndexF
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ} (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (A T : DeltaFormula 5) (fixed : Fin 16→ℕ) (index param root y z : ℕ)
    {cert graph members : ℕ}
    (hParam : ModelsSetPair (rawMem E) param omega cert)
    (hCert : ModelsSetPair (rawMem E) cert graph members)
    (hFixed : ModelsIndexGraph (rawMem E) (fun i : Fin 16=>nums i.val) fixed graph)
    (hMember : ∀ i,rawMem E (fixed i) members) :
    (actualConsequenceIndexF A T).realize (rawMem E) ![index,param,root,y,z] ↔
      RawPackedConsequence (E:=E) nums A T omega index root z fixed := by
  let R := rawMem E
  let v : Fin 5→ℕ := ![index,param,root,y,z]
  let read : (Fin 5→Fin 9)→Fin 9→Fin 9→DeltaFormula 9 :=
    fun up om c=>bindPairedRawRegisterBlockF 0 16 om c ![om,up 0,up 2,up 4]
      (rawPackedConsequenceF A T 0 1 2 3 (Fin.natAdd 4))
  let up : Fin 5→Fin 9 := fun i=>i.castSucc.castSucc.castSucc.castSucc
  let a : Fin 9 := (Fin.last 6).castSucc.castSucc
  let b : Fin 9 := Fin.last 8
  have fixedRead (s t : ℕ) :
      (read up a b).realize R (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) omega) t) cert) ↔
      RawPackedConsequence (E:=E) nums A T omega index root z fixed := by
    let w : Fin 9→ℕ := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) omega) t) cert
    let old : Fin 4→Fin 9 := ![a,up 0,up 2,up 4]
    have oldRead : w ∘ old = (![omega,index,root,z] : Fin 4→ℕ) := by
      funext i
      fin_cases i <;> rfl
    have matrix (r : Fin 16→ℕ) :
        (rawPackedConsequenceF A T 0 1 2 3 (Fin.natAdd 4)).realize R
          (Fin.append (w ∘ old) r) ↔
        RawPackedConsequence (E:=E) nums A T omega index root z r := by
      rw [oldRead]
      have mapRead : Fin.append (![omega,index,root,z] : Fin 4→ℕ) r ∘ Fin.natAdd 4 = r := by
        funext i
        exact Fin.append_right _ _ i
      have read := realize_rawPackedConsequenceF H ext A T 0 1 2 3 (Fin.natAdd 4)
        (Fin.append (![omega,index,root,z] : Fin 4→ℕ) r) (by rfl)
      rw [mapRead] at read
      exact read
    change (bindPairedRawRegisterBlockF 0 16 a b old (rawPackedConsequenceF A T 0 1 2 3 (Fin.natAdd 4))).realize (rawMem E) w ↔ _
    rw [realize_bindPairedRawRegisterBlockF H ext 0 16 a b old _ w (by rfl)]
    constructor
    · rintro ⟨g,m,r,hc,fields,run⟩
      obtain ⟨hg,hm⟩ := hc.components_unique hCert
      subst g
      subst m
      have exactR : r=fixed := by
        funext i
        exact actual_consequence_fixed_register_unique H hFixed i (by simpa only [Nat.zero_add] using (fields i).2)
      exact exactR ▸ (matrix r).mp run
    · intro run
      refine ⟨graph,members,fixed,hCert,?_,(matrix fixed).mpr run⟩
      intro i
      exact ⟨hMember i,by simpa only [Nat.zero_add,RawRunValue] using hFixed.1 i⟩
  change (bindActualPair 1 read).realize R v ↔ _
  rw [realize_bindActualPair_chained]
  constructor
  · rintro ⟨s,_,u,_,t,_,c,_,hc,run⟩
    obtain ⟨eu,ec⟩ := hc.components_unique hParam
    subst u
    subst c
    exact (fixedRead s t).mp run
  · intro h
    obtain ⟨s,t,hs,ht,hp⟩ := hParam
    exact ⟨s,(hp s).mpr (Or.inl rfl),omega,(hs omega).mpr rfl,
      t,(hp t).mpr (Or.inr rfl),cert,(ht cert).mpr (Or.inr rfl),⟨s,t,hs,ht,hp⟩,
      (fixedRead s t).mpr h⟩

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_actualConsequenceIndexF
