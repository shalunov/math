import MartinLR.Recovery.Cofinal
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}


/-- An internal strict well order of the addresses of tape bits. The
well-foundedness clause quantifies over the model's actual subsets of ω. -/
structure AddressOrder (M : Model.{u}) where
  lt : N M → N M → Prop
  defined : SeqDef M lt
  irrefl : ∀ i, ¬lt i i
  trans : ∀ {i j k}, lt i j → lt j k → lt i k
  compare : ∀ i j, i = j ∨ lt i j ∨ lt j i
  well : ∀ c : Real M, (∃ i, bit c i = 1) →
    ∃ i, bit c i = 1 ∧ ∀ j, lt j i → bit c j ≠ 1

def InternalSet (p : N M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M}, Num A i → D A (fun t => p (i t))

theorem internal_tape {p : N M → Prop} (d : InternalSet p) :
    ∃ b : Real M, ∀ i, bit b i = 1 ↔ p i := by
  obtain ⟨b,r⟩ := sep M.omega (d (Num.norm (V.root M)))
  refine ⟨⟨b,fun z hz => ((r z).mp hz).1⟩,fun i => ?_⟩
  rw [bit_one]
  change M.mem i.v b ↔ p i
  rw [r,asN_v,and_iff_right i.ok]

namespace AddressOrder
variable (o : AddressOrder M) {C : N M → Prop}

def Before (i : N M) (r s : Real M) :=
  ∀ j, o.lt j i → bit r j = bit s j

def BestBit (P : Real M → Prop) (i : N M) (r : Real M) :=
  ∀ s, P s → o.Before i r s → bit r i = 1 → bit s i = 1

def Through (P : Real M → Prop) (i : N M) (r : Real M) :=
  P r ∧ ∀ j, j = i ∨ o.lt j i → o.BestBit P j r

def Lex (r s : Real M) :=
  ∀ i, o.Before i r s → bit r i = 1 → bit s i = 1

theorem first (d : InternalSet C) (h : ∃ i, C i) :
    ∃ i, C i ∧ ∀ j, o.lt j i → ¬ C j := by
  obtain ⟨b,e⟩ := internal_tape d
  obtain ⟨n,p⟩ := h
  obtain ⟨i,a,v⟩ := o.well b ⟨n,(e _).mpr p⟩
  exact ⟨i,(e _).mp a,fun j u t => v j u ((e _).mpr t)⟩

theorem beforeD {x y : Γ → Real M} {l : Γ → N M}
    (a : Num A l) (p : RV A x) (q : RV A y) :
    D A (fun t => o.Before (l t) (x t) (y t)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (o.defined j a.up).imp ((bitD p.up j).eq (bitD q.up j))

theorem lexD : BiRegion M o.Lex := by
  intro Γ A x y p q
  apply D.allN
  let i := Num.norm (V.last A)
  exact (o.beforeD i p.up q.up).imp
    (((bitD p.up i).eq (Num.const _)).imp ((bitD q.up i).eq (Num.const _)))

theorem throughD (d : Region M P) : ChoiceDef M (o.Through P) := by
  intro Γ A i x a p
  apply D.and (d p)
  apply D.allN
  let j := Num.norm (V.last A)
  apply D.imp ((j.eq a.up).or (o.defined j a.up))
  apply allR
  let y := RV.view (V.last A.up)
  exact (d y).imp ((o.beforeD j.up p.up.up y).imp
    (((bitD p.up.up j.up).eq (Num.const _)).imp ((bitD y j.up).eq (Num.const _))))

theorem unique_cut (d : InternalSet C) (u : ∀ i j, C i → o.lt j i → C j)
    (p : P r) (q : P s) (v : ∀ i, C i → o.BestBit P i r)
    (w : ∀ i, C i → o.BestBit P i s) (i) (a : C i) : bit r i = bit s i := by
  apply Classical.byContradiction
  intro z
  have t : InternalSet (fun j => C j ∧ bit r j ≠ bit s j) :=
    fun j => (d j).and ((bitD (RV.const _) j).eq (bitD (RV.const _) j)).neg
  obtain ⟨k,⟨h,e⟩,l⟩ := o.first (C:=fun j => C j ∧ bit r j ≠ bit s j) t ⟨i,a,z⟩
  have g : o.Before k r s := fun j b => not_not.mp fun y => l j b ⟨u _ _ h b,y⟩
  have f : bit r k = 1 ↔ bit s k = 1 :=
    ⟨v k h s q g,w k h r p (fun j b => (g j b).symm)⟩
  exact e (by unfold bit; rw [bit_one,bit_one] at f; rw [propext f])

theorem antisymm (r s) (v : o.Lex r s) (w : o.Lex s r) : r = s := by
  apply Real.by_bit
  intro i
  have d : InternalSet (M:=M) (fun _ => True) :=
    fun _ => (D.no _).neg.congr (fun _ => ⟨fun _ => trivial,fun _ h => h⟩)
  apply o.unique_cut (P:=fun x => x = r ∨ x = s) d (fun _ _ _ _ => trivial)
    (.inl rfl) (.inr rfl) _ _ i trivial
  · rintro j _ _ (rfl|rfl)
    · exact fun _ => id
    exact v j
  rintro j _ _ (rfl|rfl)
  · exact w j
  exact fun _ => id

theorem initial_max (d : InternalSet C) (n : N M) :
    (∀ i, i < n → ¬ C i) ∨ ∃ j, C j ∧ ∀ i, i < n → C i → i = j ∨ o.lt i j := by
  apply D.ind (r:=fun n => (∀ i, i < n → ¬ C i) ∨
    ∃ j, C j ∧ ∀ i, i < n → C i → i = j ∨ o.lt i j) _ _ _ n
  · let a := Num.norm (V.root M)
    apply D.or
    · apply D.allN
      let i := Num.norm (V.last (base M))
      exact (i.lt a.up).imp (d i).neg
    apply D.exN
    let j := Num.norm (V.last (base M))
    apply D.and (d j)
    apply D.allN
    let i := Num.norm (V.last (base M).up)
    exact (i.lt a.up.up).imp ((d i).imp ((i.eq j.up).or (o.defined i j.up)))
  · exact .inl fun _ p => (lt0 _ p).elim
  intro n h
  by_cases t : C n
  · right
    rcases h with g|⟨j,p,q⟩
    · exact ⟨n,t,fun i e r => .inl ((ltS.mp e).resolve_right (fun a => g i a r))⟩
    rcases o.compare n j with e|e|e
    · exact ⟨j,p,fun i a r => (ltS.mp a).elim (fun b => .inl (b.trans e)) (fun b => q i b r)⟩
    · exact ⟨j,p,fun i a r => (ltS.mp a).elim (fun b => .inr (b.symm ▸ e)) (fun b => q i b r)⟩
    refine ⟨n,t,fun i a r => ?_⟩
    rcases ltS.mp a with b|b
    · exact .inl b
    exact .inr ((q i b r).elim (fun y => y.symm ▸ e) (fun y => o.trans y e))
  rcases h with g|⟨j,p,q⟩
  · exact .inl fun i a r => g i ((ltS.mp a).resolve_left fun b => t (b ▸ r)) r
  exact .inr ⟨j,p,fun i a r => q i ((ltS.mp a).resolve_left fun b => t (b ▸ r)) r⟩

end AddressOrder
end MartinLR.Recovery
