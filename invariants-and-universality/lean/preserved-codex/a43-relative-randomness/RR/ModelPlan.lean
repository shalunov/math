import RR.ModelGoodNode
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery

open Path
variable {E : Real M} {g : Real M → Real M} {G : Real M → Prop}

/-- Two cooperating families. All function variables have a single
definition in the model. No regularity estimate is part of these data. -/
structure Moves (M : Model.{u}) where
  m : N M
  k : N M
  pos : 0 < m
  aux : 0 < k
  T : N M → Real M → Real M
  U : N M → Real M → Real M
  back : N M → Real M → Real M
  cancel : N M → Real M → Real M
  stepD : FamilyD M T
  shiftD : FamilyD M U
  backD : FamilyD M back
  cancelD : FamilyD M cancel
  align : Aligned T U (eight m) (eight k)
  primary : Preserves T (eight m)
  shifted : Preserves U (eight k)
  back_eq : Undo T back (eight m)
  cancel_eq : Undo U cancel (eight k)

def Clean (S : Moves M) (G : Real M → Prop) :=
  Region M G ∧ Path.Sparse G S.T S.U (eight S.m) (eight S.k) S.k ∧ Few G S.T S.m

def WorksOn (S : Moves M) (g : Real M → Real M) (G : Real M → Prop) (p q : Op M) :=
  (∀ w l, labels w l (eight S.m) → Correct G (visible g) S.T w l p) ∧
  ReadsBack G g S.T S.m q ∧ ExactNode G g S.T S.m q

def Plan (S : Moves M) (g : Real M → Real M) (E : Real M) (b : N M) :=
  ∃ (B : Real M) (p q : Op M), Bound B b ∧
    (∀ x, ¬OpenAt B b x → ¬AllOpen E x) ∧
    ∀ G, Clean S G → (∀ x, G x → ¬OpenAt B b x) → WorksOn S g G p q

theorem plan (ad : AD M) (w : Field (fun x => (g x).v)) (s : Small E)
    (inv : ∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
      degree (g x) = degree (g y))
    (A : Moves M) (b : N M) : Plan A g E b := by
  obtain ⟨D,p,l,v,u⟩ := banks ad w s inv A.stepD A.shiftD A.cancelD A.align A.primary A.shifted
    A.cancel_eq (threshold_gap A.aux) (S b)
  obtain ⟨F,q,y,_,r⟩ := two_endpoints ad w s inv A.backD (S b) (eight A.m)
  have l' : Thin (OpenAt D (S b)) (S b) := ⟨D,l,fun _ => id⟩
  have y' : Thin (OpenAt F (S b)) (S b) := ⟨F,y,fun _ => id⟩
  obtain ⟨B,c,hb⟩ := l'.either y'
  have d₁ (x) (f : ¬OpenAt B b x) : ¬OpenAt D (S b) x := fun p => f (hb _ (.inl p))
  have d₂ (x) (f : ¬OpenAt B b x) : ¬OpenAt F (S b) x := fun p => f (hb _ (.inr p))
  refine ⟨B,p,q,c,fun x h => v x (d₁ x h),?_⟩
  intro G f sub
  have h : ReadsBack G g A.T A.m q := by
    intro i t x z j
    have a := r i t (A.T i x) (d₂ _ (sub _ j))
    rw [A.back_eq _ t x] at a
    exact a (d₂ _ (sub _ z)) (A.primary i t x).symm
  exact ⟨u G f.1 (fun x v => d₁ x (sub x v)) f.2.1,h,exact_node A.stepD f.1 f.2.2 h⟩

/-- The AD-selected field and null code are fixed before all recodings
and thresholds. Both programs are fixed before any clean domain. -/
theorem selected_plan (ad : AD M) {F : Real M → M.obj} (f : DegreeMap F)
    {a : Real M → Real M} {D : Real M} (d : Field (fun t => (a t).v))
    (s : Small D) (v : ∀ x y, ¬AllOpen D x → ¬AllOpen D y → degree x = degree y →
      degree (a x) = degree (a y)) :
    ∃ (g : Real M → Real M) (C E : Real M), Field (fun x => (g x).v) ∧
      (∀ t, Reads C t (g t)) ∧ Small E ∧ (∀ x, ¬AllOpen E x → ¬AllOpen D x) ∧
      (∀ x, ¬AllOpen E x → F (a x) = degree (g x)) ∧
      (∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
        degree (g x) = degree (g y)) ∧
      ∀ (S : Moves M) (b : N M), Plan S g E b := by
  obtain ⟨g,C,E,w,r,u,b,j,h⟩ := select_common ad f d s v
  exact ⟨g,C,E,w,r,u,b,j,h,plan ad w u h⟩

end Lottery

end Listing
end RR.Internal
