module
public import WholeDemandBudgetExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.OpenReceiver.Demand
open MenuNormalization
open IU.ValencyUpper
noncomputable section
variable {P : Palette.{u}} {κ m : Cardinal.{u}} {I : Type u} (D : I → Demand P κ m)

def sumPoint {i : I} (x : (D i).Point) :
    Σ a : (Σ i, (D i).Index), (D a.1).X a.2 :=
  ⟨⟨i,x.1⟩,x.2⟩

theorem sumPoint_injective {i : I} : Function.Injective (sumPoint D (i:=i)) := by
  intro x y h
  rcases x with ⟨x,u⟩
  rcases y with ⟨y,v⟩
  have hxy : x = y := eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst h)).2
  subst y
  exact congrArg (Sigma.mk x) (eq_of_heq (Sigma.mk.inj h).2)

def sum : Demand P κ m where
  Index := Σ i, (D i).Index
  scale a := (D a.1).scale a.2
  pkt a := (D a.1).pkt a.2
  up a := ((D a.1).up a.2).map (sumPoint D)
  rank a := (D a.1).rank a.2
  proper := by
    rintro ⟨i,j⟩ ⟨k,l⟩ x h
    change Option.map (sumPoint D) ((D i).up j) = some ⟨⟨k,l⟩,x⟩ at h
    cases he : (D i).up j with
    | none => rw [he] at h; cases h
    | some z =>
      rcases z with ⟨d,w⟩
      rw [he] at h
      have hs := Option.some.inj h
      cases hs
      exact (D i).proper he
  tie := by
    rintro ⟨i,j⟩ ⟨k,l⟩ x h
    change Option.map (sumPoint D) ((D i).up j) = some ⟨⟨k,l⟩,x⟩ at h
    cases he : (D i).up j with
    | none => rw [he] at h; cases h
    | some z =>
      rcases z with ⟨d,w⟩
      rw [he] at h
      have hs := Option.some.inj h
      cases hs
      exact (D i).tie he
  startBridge := by
    rintro ⟨i,j⟩ h
    change Option.map (sumPoint D) ((D i).up j) = none at h
    cases he : (D i).up j with
    | none => exact (D i).startBridge j he
    | some z => rw [he] at h; cases h

theorem sum_none {i : I} (a : (D i).Index) :
    (sum D).up ⟨i,a⟩ = none ↔ (D i).up a = none := by
  change Option.map (sumPoint D) ((D i).up a) = none ↔ _
  cases (D i).up a <;> simp

theorem locatedChild {i : I} {a : (D i).Index} {x : (D i).X a}
    (u : (sum D).Children ⟨⟨i,a⟩,x⟩) :
    ∃ z : (D i).Children ⟨a,x⟩, u.val = ⟨i,z.val⟩ := by
  rcases u with ⟨⟨k,j⟩,hu⟩
  change ((D k).up j).map (sumPoint D) = some ⟨⟨i,a⟩,x⟩ at hu
  cases hJ : (D k).up j with
  | none => rw [hJ] at hu; cases hu
  | some z =>
    rcases z with ⟨l,w⟩
    rw [hJ] at hu
    have he := Option.some.inj hu
    cases he
    exact ⟨⟨j,hJ⟩,rfl⟩

theorem sum_child_le
    (hC : ∀ i j x d, ((D i).pkt j).exit x = some d →
      Cardinal.mk ((D i).Children ⟨j,x⟩) ≤ d.value)
    (j : (sum D).Index) (x : (sum D).X j) (d : DegreeCode κ)
    (h : ((sum D).pkt j).exit x = some d) :
    Cardinal.mk ((sum D).Children ⟨j,x⟩) ≤ d.value := by
  rcases j with ⟨i,j⟩
  let g (a : (sum D).Children ⟨⟨i,j⟩,x⟩) : (D i).Children ⟨j,x⟩ :=
    (locatedChild D a).choose
  have hg : Function.Injective g := fun a b h =>
    Subtype.ext ((locatedChild D a).choose_spec.trans
      ((congrArg (fun z : (D i).Children ⟨j,x⟩ => (⟨i,z.val⟩ : (sum D).Index)) h).trans
        (locatedChild D b).choose_spec.symm))
  exact (Cardinal.mk_le_of_injective hg).trans (hC i j x d h)

theorem sum_start_le (L : I → Cardinal.{u}) (b : Cardinal.{u})
    (hL : Cardinal.mk {i // L i ≤ b} ≤ b)
    (hU : ∀ i (a : (D i).Index), (D i).up a = none → ((D i).scale a).value = L i)
    (hUn : ∀ i (a b : (D i).Index), (D i).up a = none → (D i).up b = none → a = b) :
    Cardinal.mk {u : (sum D).StartsSet // ((sum D).scale u.val).value ≤ b} ≤ b := by
  let T := {u : (sum D).StartsSet // ((sum D).scale u.val).value ≤ b}
  let g (u : T) : {i // L i ≤ b} :=
    ⟨u.val.val.1,(hU _ _ ((sum_none D _).mp u.val.property)).symm.trans_le u.property⟩
  have hg : Function.Injective g := by
    rintro ⟨⟨⟨i,x⟩,hx⟩,hS⟩ ⟨⟨⟨j,y⟩,hy⟩,hT⟩ h
    have hEq : i = j := congrArg (fun z : {i // L i ≤ b} => z.val) h
    subst j
    have he := hUn i x y ((sum_none D x).mp hx) ((sum_none D y).mp hy)
    subst y
    rfl
  exact (Cardinal.mk_le_of_injective hg).trans hL

#print axioms sum
#print axioms sum_child_le
#print axioms sum_start_le
end
end IU.Root.BlockIncidence.OpenReceiver.Demand
