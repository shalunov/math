import IU1712Models
import IU1772SingularsOmega
/-! Recover the pre-existing §17.1.2 membership sentence and budget
comparison on the two internal products. The budgets are sets in the
model, not cardinalities of ambient enumerations. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
noncomputable section
universe u
namespace IU1712.Pairing
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
open MixedBV.Ground.Relative.Native Signed Fusion Uniform
variable {M N D L V S T E J a r s v t O : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

/-- Internal injections into initial ordinals give the ground enumerations
used by the original roster receiver, also for the empty set. -/
theorem ordinal_choice (W : Space M) (ac : ∀ X ∈ M, Indexed M X) : Join.OrdinalChoice M := by
  intro X xm
  by_cases ne : ∃ x, x ∈ X
  · obtain ⟨x,hx⟩ := ne
    have ix := ac X xm
    obtain ⟨t,tm,it,f,fm,k⟩ := ix.2
    let R := pairSep (fun i y => ∀ a ∈ X, pair a i ∈ f → a = y) t X
    have p := two xm fm
    have rm : R ∈ M := relation W tm xm p _
      (Test.every W (parameter p 0).up.up
        ((Test.edge W Slot.new Slot.new.up.up (parameter p 1).up.up.up).imp
          (Test.eq Slot.new Slot.new.up)))
    have all (i) (hi : i ∈ t) : ∃ y ∈ X, pair i y ∈ R := by
      by_cases e : ∃ y ∈ X, pair y i ∈ f
      · obtain ⟨y,h,p⟩ := e
        exact ⟨_,h,rel_pair.mpr ⟨hi,h,fun _ _ q => k.2 _ _ _ q p⟩⟩
      exact ⟨_,hx,rel_pair.mpr ⟨hi,hx,fun _ h q => (e ⟨_,h,q⟩).elim⟩⟩
    obtain ⟨g,gm,hg,sub⟩ := Thin.selected_fn W tm ix rm all
    refine ⟨_,tm,it.1.1,_,gm,hg,?_⟩
    intro y hy
    obtain ⟨i,hi,p⟩ := Join.maps k.1 hy
    obtain ⟨w,q,_⟩ := hg.2 _ hi
    obtain rfl := (rel_pair.mp (sub _ _ q)).2.2 _ hy p
    exact ⟨_,hi,q⟩
  have no (x) (h : x ∈ X) : False := ne ⟨_,h⟩
  have o : OrdinalSet X :=
    ⟨fun _ h => (no _ h).elim,fun _ h => (no _ h).elim,fun _ h => (no _ h).elim⟩
  obtain ⟨f,fm,i⟩ := identity_below W xm (show X ⊆ X from fun _ h => h)
  exact ⟨_,xm,o,_,fm,i.1,fun _ h => (no _ h).elim⟩

theorem num_von (i : Nat) : num.{u} i = Code.von i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [num,Code.von_succ,ih]

theorem digits_omega (o : Digits O) : O = omega := by
  apply ZFSet.ext
  intro x
  rw [o.2]
  constructor
  · rintro ⟨i,rfl⟩
    rw [num_von]
    exact Code.von_mem i
  intro h
  obtain ⟨i,e⟩ := Code.omega_cases h
  exact ⟨_,e.trans (num_von i).symm⟩

theorem one_lt (h : Target M a L) : ({∅} : ZFSet.{u}) ∈ L := by
  obtain ⟨O,_,o,_⟩ := h.gap
  have l := Singulars.digits_sub o h.singular.1 (o.mem 1)
  have e : num.{u} 1 = ({∅} : ZFSet.{u}) := by
    apply ZFSet.ext
    intro x
    rw [num,num,mem_insert_iff,mem_singleton]
    exact or_iff_left (notMem_empty _)
  exact e ▸ l

theorem initial_one (o : OrdinalSet L) (h : ({∅} : ZFSet.{u}) ∈ L) :
    Initial N {∅} := by
  refine ⟨o.sub h,?_⟩
  rintro y hy ⟨f,_,inj⟩
  obtain rfl := mem_singleton.mp hy
  obtain ⟨x,u,_⟩ := inj.1.2 ∅ (mem_singleton.mpr rfl)
  exact notMem_empty _ (pair_mem_prod.mp (inj.1.1 u)).2

def RosterMinimum (B : GroundZF M) (P : InternalForcing M) (G : Set P.Conditions)
    (m : Arrow) (L t : ZFSet.{u}) :=
  let N := extension P G
  Code.Least m N omega L t ∧ (Code.minimumFormula m).Realize N [omega,L,t] ∧
  (∀ I ∈ N, (Join.PublicCover m N L I ↔ Code.RosterCovers m N omega L I) ∧
    (Code.RosterCovers m N omega L I ↔ Below N t I)) ∧
  ∃ lm : L ∈ M, ∀ i : Relative.Code P,
    Join.Named B G m (Relative.Code.old B P lm) i ↔ Below N t (i.get G)

theorem roster_minimum (B : GroundZF M) (ac : ∀ X ∈ M, Indexed M X) (g : Generic P G)
    (lm : L ∈ M) (om : omega ∈ extension P G) (tm : t ∈ extension P G)
    (it : Initial (extension P G) t) (m : Arrow)
    (h : Minimum (extension P G) (Join.kind m) L t) : RosterMinimum B P G m L t := by
  let N := extension P G
  have W := generic_space B g
  have ch := ordinal_choice (ground_space P B) ac
  have l := ground_subset_extension P (B.basic.checkFragment P) g lm
  have fr : Code.FiniteFrame N :=
    ⟨⟨W.down,W.pairing⟩,W.down om omega_zero,fun {_ _} hx hy => insert_mem W hx hy⟩
  have iff' := fun {I} (hi : I ∈ N) => Join.genericFamilies B g ch fr m lm hi
  obtain ⟨I,im,F,fm,⟨f,fn,inj,_⟩,c⟩ := h.1
  have atT := Join.moveBudget W l im tm ⟨_,fn,inj⟩ ((iff' im).mp ⟨_,fm,c⟩)
  have all (K) (km : K ∈ N) : Code.RosterCovers m N omega L K ↔ Below N t K := by
    constructor
    · intro y
      obtain ⟨A,am,p⟩ := (iff' km).mpr y
      exact h.2 _ km _ am p
    intro b
    exact Join.moveBudget W l tm km b atT
  have least : Code.Least m N omega L t :=
    ⟨atT,fun _ k y => it.2 _ k ((all _ (W.down tm k)).mp y)⟩
  have ok : Code.Valid N [omega,L,t] :=
    Code.extend (Code.extend (Code.extend (by simp [Code.Valid]) tm) l) om
  exact ⟨least,(Code.interpret fr.toFrame _ ok _ (Code.minimumScope m)).mpr
    ((Code.minimumEval m _ _ _ _).mpr least),fun _ k => ⟨iff' k,all _ k⟩,lm,
    fun i => (Join.namedRoster B g ch fr m lm i).trans (all _ (i.mem G))⟩

end IU1712.Pairing
end
