import RR.ModelCubeCatalogPoint
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

open OpenMass
variable {V : N M → Real M} {B : Real M} {C : N M → N M → Prop}

/-- The cheap firing certificate, when it exists, is chosen before the
answer on the common grid. -/
def Alternative (o : Op M) (B : Real M) (C : N M → N M → Prop)
    (f : Fn M) (d h m n : N M) :=
  ∃ k, k < pow (mesh m) ∧ MeshPoint C d h (mesh m) k ∧
    (∃ w, Answer C (sectionAt w) d h (mesh m) k) ∧
    (Hits o B (cp m k) →
      ∃ y, Fires o B (cp m k) y ∧ stretch (cost f n (lo y)) (precision m) < pow (scale (lo y)) ∧
        ∀ w, Answer C (sectionAt w) d h (mesh m) k →
          stretch (cost f n (lo y)) (scale (stamp w h d)) <
            stretch (cost f n (stamp w h d)) (scale (lo y)))

theorem grid_alternative (r : SeqDef M C) (s : ∀ i z, C i z → Level h z)
    (v : Defended o B f listLength V) (b : Gap C f (V m) d h m n (listLength m)) :
    Alternative o B C f d h m n := by
  obtain ⟨k,a,p,u,t,_,j,c,q⟩ := b
  refine ⟨k,u,t,answer_exists r s t,fun z => ?_⟩
  obtain ⟨y,g,e⟩ := v m n p a j c _ (listed_index u) z
  exact ⟨y,g,e,fun w h => strict_compare e
    (singleton_high (f:=f) (n:=n) s h (fun x d => (q x d).1))⟩

def AllGrids (o : Op M) (B : Real M) (f : Fn M) (a n H : N M) :=
  ∀ h, H ≤ h → ∀ m d, n ≤ d → extent (S n) h ≤ d →
    ∀ F G, Inside F → Inside G → Lists (Level (S d)) (pow (S d)) F →
      Lists (Outside (S d) (plus n m)) (pow (plus (S d) (plus n m))) G →
      ∃ i j, a ≤ i ∧ i < n ∧
        Alternative o B (testRow B (reader M) F G (ev a) (plus n m) i h)
          f (plus (S d) (plus n m)) h i j

theorem all_grids (v : Defended o B f listLength V)
    (r : ∀ h, l ≤ h → Missing B f listLength V a n h) :
    AllGrids o B f a n l := by
  intro h k m d y z F G u b p q
  obtain ⟨i,j,c,t,g⟩ := r h k m d y z F G u b p q
  exact ⟨i,j,c,t,grid_alternative (testRowD _ _ u b _ _ _ _) (fun _ _ b => b.1) v g⟩

end RR.Internal.Cubical
