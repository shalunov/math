import Directed.FamilyLift
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Labels
open RR.Internal.Consumer
variable {I K D₀ : M.obj} {v : Γ → M.obj}

variable {D : Real M → Prop} {F : Real M → Real M}

/-- The full-measure domain is definable in the model.  No index
transport is assumed. It is recovered uniquely from the two lists. -/
structure Rows (B : Real M) (k : N M) (F : Real M → Real M)
    (D : Real M → Prop) : Prop where
  field : Field (fun x => (F x).v)
  region : Region M D
  full : AE D
  unique : ∀ x, D x → ∀ i, i < k → ∀ j, j < k →
    degree (column (F x) i) = degree (column (F x) j) → i = j
  transfer : ∀ x y, D x → D y → degree (join B x) = degree (join B y) →
    ∀ i, i < k → ∃ j, j < k ∧ degree (column (F x) i) = degree (column (F y) j)

def Diffuse (k : N M) (F : Real M → Real M) :=
  ∀ d : M.obj, AE (fun x => ∀ i, i < k → degree (column (F x) i) ≠ d)

def Support (J : Real M → M.obj) (B : Real M) (K : M.obj) :=
  (∃ n W, Presents K n W) ∧
  AE (fun y => ∀ d, M.mem d K → M.mem d (J (join B y))) ∧
  ∀ d, ¬ M.mem d K → AE (fun y => ¬ M.mem d (J (join B y)))

theorem support_exists (ad : AD M) (g : Family J) (B : Real M) :
    ∃ K, Support J B K ∧ ∀ d, M.mem d K ↔ Positive (fun x => M.mem d (J (join B x))) := by
  obtain ⟨K,a,p,u⟩ := atoms ad g B
  obtain ⟨x,h⟩ := p.exists_mem
  obtain ⟨_,_,r⟩ := g.2.1 (join B x)
  exact ⟨K,⟨r.filter h,p,u⟩,fun d => (a d).trans (recurrent_iff ad g)⟩

theorem rows_of_selection (g : Family J) (p : Support J B K)
    (l : Field (fun x => (F x).v))
    (r : AE (fun x => Residual (J (join B x)) K k (F x))) :
    Rows B k F (fun x => Residual (J (join B x)) K k (F x)) ∧ Diffuse k F := by
  have v : Region M (fun x => Residual (J (join B x)) K k (F x)) :=
    fun x => residualD (g.1.graph ((RV.const B).join x)) K (Num.const k) (l.graph x)
  refine ⟨⟨l,v,r,fun _ e _ i _ j => e.inj i j,?_⟩,?_⟩
  · intro x y h e b i a
    have t := (h.mem _).mpr ⟨i,a,rfl⟩
    rw [g.2.2 _ _ b] at t
    obtain ⟨j,u,w⟩ := (e.mem _).mp t
    exact ⟨_,u,w.symm⟩
  intro d
  by_cases a : M.mem d K
  · exact r.mono fun _ e i b q => ((e.mem d).mpr ⟨_,b,q⟩).2 a
  exact (r.both (p.2.2 d a)).mono fun _ h i b q => h.2 ((h.1.mem d).mpr ⟨_,b,q⟩).1

theorem finite_lift (ad : AD M) (g : Family J) (B : Real M) :
    ∃ (K : M.obj) (k : N M) (F : Real M → Real M) (C : Real M),
      Support J B K ∧ (∀ d, M.mem d K ↔ Positive (fun x => M.mem d (J (join B x)))) ∧
      (∀ x, Reads C x (F x)) ∧
      Rows B k F (fun x => Residual (J (join B x)) K k (F x)) ∧ Diffuse k F := by
  obtain ⟨K,h,d⟩ := support_exists ad g B
  obtain ⟨k,F,C,l,q,a⟩ := choose_rows ad g B K
  exact ⟨K,k,F,C,h,d,q,rows_of_selection g h l a⟩

theorem Rows.matching (r : Rows B k F D) (u : D X) (v : D Y)
    (e : degree (join B X) = degree (join B Y)) (a : i < k) :
    ∃ j, j < k ∧ degree (column (F X) i) = degree (column (F Y) j) ∧
      ∀ m, m < k → degree (column (F X) i) = degree (column (F Y) m) → m = j := by
  obtain ⟨j,b,h⟩ := r.transfer X Y u v e _ a
  exact ⟨j,b,h,fun m l p => r.unique _ v _ l _ b (p.symm.trans h)⟩

end Labels

end Directed
