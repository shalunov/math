import RR.ModelGridVerify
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

open Representation Joint
variable {B R T U X Y : Real M} {p₁ q₁ : Op M}

variable {α β γ δ ε ζ η : Fn M}

def Valid (B : Real M) (τ m k d n h w l : N M) :=
  n ≤ d ∧ n ≤ h ∧ Plane d n (look l) ∧
    stretch k (plus (plus d n) h) ≤ stretch (gridSize (clipped w h) (pow (plus d n))) (mesh m) ∧
    ∀ i, i < pow (plus d n) → ∀ z, clipped w h i z → event B τ n h m (look l i) z

theorem valid_test {θ : Fn M} (y : Computes (Null M) θ) (u : Computes (Null M) α) (v : Computes (Null M) β)
    (a : Computes (Null M) γ) (b : Computes (Null M) δ)
    (c : Computes (Null M) ε) (d : Computes (Null M) ζ) (e : Computes (Null M) η) :
    Test (fun i B => Valid B (θ i) (α i) (β i) (γ i) (δ i) (ε i) (ζ i) (η i)) := by
  have n := shiftPC (kon 1) (a.add b)
  apply (test_check (Check.le b a)).both
  apply (test_check (Check.le b c)).both
  apply (test_check (list_check a b e)).both
  apply (test_check (Check.le (shiftPC v ((a.add b).add c))
    (shiftPC (sizePC d c n) (meshPC u)))).both
  let F := fun i j z B => clipped (ζ i) (ε i) j z → event B (θ i) (δ i) (ε i) (α i) (look (η i) j) z
  have t := (levelPC (c.ap ident.left.left) ident.right).both
    (Representation.maskPC (d.ap ident.left.left) (ident.left.right.pair ident.right))
  have r := Test.unless t (event_test (y.ap ident.left.left) (b.ap ident.left.left) (c.ap ident.left.left)
    (u.ap ident.left.left) ((e.ap ident.left.left).look ident.left.right) ident.right)
  have q := Test.every (F:=fun x z => F (lo x) (hi x) z) r
    (lastWordPC (c.ap ident.left)).succ
  apply (Test.every (F:=fun i j B => ∀ z, z < S (lastWord (ε i)) → F i j z B) q n).congr
  intro i B
  exact ⟨fun a j b z h => a _ b _ (ltS.mpr (level_le _ _ h.1)) h,
    fun a j b z _ => a j b z⟩

def proposal (d n h w l : N M) := cp d (cp n (cp h (cp w l)))

def parcel (x : N M) := stamp (lo (hi (hi (hi x)))) (lo (hi (hi x))) (plus (lo x) (lo (hi x)))

def ValidAt (i : N M) (B : Real M) :=
  let x := hi i
  Valid B (lo (lo i)) (lo (hi (lo i))) (hi (hi (lo i))) (lo x) (lo (hi x)) (lo (hi (hi x)))
    (lo (hi (hi (hi x)))) (hi (hi (hi (hi x))))

theorem proposal_test (M : Model.{u}) : Test (ValidAt (M:=M)) :=
  valid_test ident.left.left ident.left.right.left ident.left.right.right ident.right.left ident.right.right.left
    ident.right.right.right.left ident.right.right.right.right.left ident.right.right.right.right.right

theorem parcelPC (u : Computes (Null M) α) :
    Computes (Null M) (fun i => parcel (α i)) :=
  u.right.right.right.left.pair (u.right.right.left.pair (u.left.add u.right.left))

end RR.Internal.Cubical
