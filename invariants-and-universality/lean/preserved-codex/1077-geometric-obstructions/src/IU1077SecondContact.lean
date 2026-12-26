import IU1077ConnectorMatch
set_option autoImplicit false
namespace IU1077.Graded
open Presentation Function Subgroup
variable {Q : Type} [Group Q]

/-- Compare two connector positions. On either side the marked vertices
can slide by independent whole periods. On the outgoing side also
compare the next period mark. -/
def align (a b u v g h : Q) : Prop :=
  ∃ i j k l : ℤ, u*a^i = v*b^j ∧ u*g*a^k = v*h*b^l ∧
    u*g*a^(k+1) = v*h*b^(l+1)

theorem align_period {a b u v g h : Q} (he : align a b u v g h) : a = b := by
  obtain ⟨i,j,k,l,_,hs,ht⟩ := he
  rw [zpow_add,zpow_add,zpow_one,zpow_one,← mul_assoc,← mul_assoc,hs] at ht
  exact mul_left_cancel ht

theorem align_dc {a u v g h : Q} (he : align a a u v g h) : DC a g h := by
  obtain ⟨_,_,_,_,hx,hy,_⟩ := he
  exact bridge_dc hx hy

theorem align_intersection {a u v g : Q} (he : align a a u v g g) :
    u⁻¹*v ∈ zpowers a ∧ g⁻¹*(u⁻¹*v)*g ∈ zpowers a := by
  obtain ⟨_,_,_,_,hx,hy,_⟩ := he
  refine ⟨shifted hx,?_⟩
  simpa only [mul_inv_rev,mul_assoc] using shifted hy

namespace Parameters
variable (P : Parameters)

def contact (k : ℕ) (A B : Word) (i j : Fin 2) (T U : Word) (g h : F₂) :=
  ∃ σ : P.Position ≃ P.Position, ∀ r : P.Position,
    align (value (P.q k) A) (value (P.q k) B)
      (P.q k (g*P.prefixAt A i T r)) (P.q k (h*P.prefixAt B j U (σ r)))
      (P.connector (P.q k) i T r) (P.connector (P.q k) j U (σ r))

theorem align_labels {k : ℕ} {A B T U : Word} {i j : Fin 2} {u v : F₂}
    (hg : 2 ≤ P.gaps)
    (ha : (A,some (i,T)) ∈ P.newAt (P.catalog k) (k+1))
    (hb : (B,some (j,U)) ∈ P.newAt (P.catalog k) (k+1))
    (he : P.contact k A B i j T U u v) :
    A = B ∧ i = j ∧ T = U ∧
      align (value (P.q k) A) (value (P.q k) A) (P.q k u) (P.q k v)
        (P.q k (FreeGroup.of i)) (P.q k (FreeGroup.of i)) := by
  obtain ⟨σ,hσ⟩ := he
  have ep := align_period (hσ 0)
  have eab : A = B := period_unique (P.q k) ha.1 hb.1
    (Or.inl (ep ▸ IsConj.refl _))
  subst B
  have hi : P.allowed (P.catalog k) A i T := ha.2
  have hj : P.allowed (P.catalog k) A j U := hb.2
  obtain ⟨e,ei,et⟩ := P.connector_match hg hi hj (σ := σ) (fun r => align_dc (hσ r))
  refine ⟨rfl,ei,et,?_⟩
  simpa only [e,prefixAt,connector,ite_true,mul_one,← ei] using hσ 0

/-- Concrete alternative to cancellation. An outside generator
conjugates a nonidentity element of a period subgroup back into it
in the previous quotient. -/
def crossing (k : ℕ) (A : Word) (i : Fin 2) : Prop :=
  let S := zpowers (value (P.q k) A)
  let x := P.q k (FreeGroup.of i)
  x ∉ S ∧ ∃ z ∈ S, z ≠ 1 ∧ x⁻¹*z*x ∈ S

theorem second_contact {k : ℕ} {l m : P.Label} (hl : P.rank l = k+1)
    (hm : P.rank m = k+1) {A B T U : Word} {i j : Fin 2}
    (hl' : l.val = (A,some (i,T))) (hm' : m.val = (B,some (j,U)))
    {s : Bool} {u v : F₂} {a b w : Disk P.Label}
    (hw : ∀ c ∈ w, P.rank c.idx ≤ k) (hg : 2 ≤ P.gaps)
    (he : P.contact k A B i j T U u v) :
    GradedPair P.relator P.rank
      (a ++ (⟨l,s,u⟩ : Cell P.Label) :: (w ++ ⟨m,!s,v⟩ :: b)) ∨ P.crossing k A i := by
  have ha := P.new_key hl
  have hb := P.new_key hm
  rw [hl'] at ha
  rw [hm'] at hb
  obtain ⟨rfl,rfl,rfl,hh⟩ := P.align_labels hg ha hb he
  have elem : l = m := Subtype.ext (hl'.trans hm'.symm)
  subst m
  by_cases hv : P.q k u = P.q k v
  · left
    apply P.across (z := 1) hl (Commute.one_left _)
    rw [mul_one,map_mul,P.transparent hw,one_mul,hv]
  right
  have hi : P.allowed (P.catalog k) A i T := ha.2
  obtain ⟨h₁,h₂⟩ := align_intersection hh
  exact ⟨hi.2.1,_,h₁,fun h => hv (inv_mul_eq_one.mp h),h₂⟩

end Parameters
end IU1077.Graded
