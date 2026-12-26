import IU4102FiniteSymbols
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def DefaultSymbolSlot (I p₀ n p : V) : Prop :=
  (void n ∧ p = p₀) ∨ ∃ k, succ k n ∧
    (val I p k ∨ ((¬ ∃ q, val I q k) ∧ p = p₀))

def defaultSymbolSlotF (I p₀ n p : Nat) : F :=
  alt (both (voidF n) (.eq p p₀)) <|
    ex (both (succF 0 (n+1)) <|
      alt (valF (I+1) (p+1) 0)
        (both (.imp (ex (valF (I+2) 0 1)) .bot) (.eq (p+1) (p₀+1))))

theorem defaultSymbolSlotS (s : Nat → V) (I p₀ n p : Nat) :
    sat (defaultSymbolSlotF I p₀ n p) s ↔ DefaultSymbolSlot (s I) (s p₀) (s n) (s p) := by
  simp only [defaultSymbolSlotF,DefaultSymbolSlot,orS,andS,voidS,sat,exS,succS,valS,push,Not]

theorem denseSymbolSlotUnique (H : ZF V) {w I p₀ n : V}
    (hw : omega w) (iI : inj I) (nw : n ∈ w) :
    ∃ p, ∀ q, DefaultSymbolSlot I p₀ n q ↔ q = p := by
  rcases natCases H hw n nw with vz|⟨k,_,kn⟩
  · refine ⟨p₀,fun q => ⟨?_,fun e => .inl ⟨vz,e⟩⟩⟩
    rintro (⟨_,e⟩|⟨k,s,_⟩)
    · exact e
    · exact (vz k (succMem s)).elim
  · by_cases used : ∃ p, val I p k
    · obtain ⟨p,pk⟩ := used
      refine ⟨p,fun q => ⟨?_,fun e => .inr ⟨k,kn,.inl (e.symm ▸ pk)⟩⟩⟩
      rintro (⟨vz,_⟩|⟨k',s,qk|⟨no,_⟩⟩)
      · exact (vz k (succMem kn)).elim
      · exact iI q p k ((succUniq H s kn) ▸ qk) pk
      · exact (no ⟨p,(succUniq H s kn).symm ▸ pk⟩).elim
    · refine ⟨p₀,fun q => ⟨?_,fun e => .inr ⟨k,kn,.inr ⟨used,e⟩⟩⟩⟩
      rintro (⟨vz,_⟩|⟨k',s,qk|⟨_,e⟩⟩)
      · exact (vz k (succMem kn)).elim
      · exact (used ⟨q,(succUniq H s kn) ▸ qk⟩).elim
      · exact e

/-- Model-internal whole enumeration from one exact injection; empty
indices and index zero have the designated default. This is natural
enumeration of *codes*, not choice of semantic representatives. -/
theorem actualDefaultEnumeration (H : ZF V) {w I p₀ : V} {X : V → Prop}
    (hw : omega w) (gI : graph I X (el w)) (iI : inj I) (hp₀ : X p₀) :
    ∃ F', graph F' (el w) X ∧ onto F' X ∧
      ∀ n p, val F' n p ↔ n ∈ w ∧ DefaultSymbolSlot I p₀ n p := by
  obtain ⟨F',gF,eF⟩ := makeGraph H ⟨w,fun _ => Iff.rfl⟩ (DefaultSymbolSlot I p₀)
    (ex (both (pairF 1 2 0) (defaultSymbolSlotF 3 4 2 0)))
    (push I fun _ => p₀) (by intros; simp only [exS,andS,pairS,defaultSymbolSlotS,push])
    (by
      rintro _ p _ (⟨_,e⟩|⟨k,_,pk|⟨_,e⟩⟩)
      · exact e.symm ▸ hp₀
      · exact (typed gI pk).1
      · exact e.symm ▸ hp₀)
    (fun n nw => denseSymbolSlotUnique H hw iI nw)
  refine ⟨F',gF,?_,eF⟩
  intro p hp
  obtain ⟨k,pk⟩ := total gI hp
  obtain ⟨n,nw,kn⟩ := hw.1.2 k (typed gI pk).2
  exact ⟨n,(eF n p).mpr ⟨nw,.inr ⟨k,kn,.inl pk⟩⟩⟩

/-- Simultaneously enumerates all local data of the printed form
(integer, finite tuple), with (0, empty) at physical index zero.
Even an empty earlier alphabet has the default and all empty
integer headers. -/
theorem actualFiniteSymbolRoster (H : ZF V) {w X z : V}
    (hw : omega w) (ad : AD w) (zw : z ∈ w) (zz : void z)
    (cnt : emb (el X) (el w)) :
    ∃ p₀ F', pair p₀ z z ∧ graph F' (el w) (FiniteSymbol w X) ∧
       onto F' (FiniteSymbol w X) ∧ val F' z p₀ := by
  obtain ⟨p₀,e₀⟩ := pairExists H z z
  have gz : maps z z X := ⟨fun p hp => (zz p hp).elim,fun n nz => (zz n nz).elim⟩
  obtain ⟨I,iI,ii⟩ := actualFiniteSymbolsCountable H hw ad cnt
  obtain ⟨F',gF,ontoF,eF⟩ := actualDefaultEnumeration H hw iI ii
    (show FiniteSymbol w X p₀ from ⟨z,z,zw,⟨z,zw,gz⟩,e₀⟩)
  exact ⟨p₀,F',e₀,gF,ontoF,(eF z p₀).mpr ⟨zw,.inl ⟨zz,rfl⟩⟩⟩

end IU4102.Native
