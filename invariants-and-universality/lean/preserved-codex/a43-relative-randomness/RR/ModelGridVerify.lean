import RR.ModelGridEventTest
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

theorem imp_check (p : Check (Null M) P) (q : Check (Null M) Q) :
    Check (Null M) (fun i => P i → Q i) := by
  apply (p.both q.neg).neg.congr
  intro i
  exact ⟨fun h e => not_not.mp (fun s => h ⟨e,s⟩),fun h ⟨a,b⟩ => b (h a)⟩

theorem list_check (a : Computes (Null M) α) (b : Computes (Null M) β)
    (c : Computes (Null M) γ) :
    Check (Null M) (fun i => Plane (α i) (β i) (look (γ i))) := by
  let D := fun i => pow (plus (α i) (β i))
  let S := fun i j => Level (α i) (lo (look (γ i) j)) ∧ Level (β i) (hi (look (γ i) j))
  let I := fun i j k => look (γ i) j = look (γ i) k → j = k
  have t : Computes (Null M) D := shiftPC (kon _) (a.add b)
  have y := (c.ap ident.left).look ident.right
  have s := checkEvery (T:=S) ((levelPC (a.ap ident.left) y.left).both
    (levelPC (b.ap ident.left) y.right)) t
  have q := c.ap ident.left.left
  have u := checkEvery (T:=fun i j => ∀ k, k < D i → I i j k)
    (checkEvery (T:=fun x k => I (lo x) (hi x) k)
      (imp_check (Check.eq (q.look ident.left.right) (q.look ident.right))
        (Check.eq ident.left.right ident.right)) (t.ap ident.left)) t
  apply (s.both u).congr
  intro i
  constructor
  · rintro ⟨h,v⟩
    exact plane_of_inj (look_in _) (fun j l =>
      ⟨_,_,(Listing.Lottery.Shift.full_pair _).symm,h j l⟩) (fun j k l z => v j l k z)
  intro h
  refine ⟨fun j l => ?_,fun j l k z => h.1 _ _ l z⟩
  obtain ⟨x,y,w,p,q⟩ := h.has l
  simp only [S,w,lo_cp,hi_cp]
  exact ⟨p,q⟩

theorem sizePC (a : Computes (Null M) α) (b : Computes (Null M) β)
    (c : Computes (Null M) γ) :
    Computes (Null M) (fun i => gridSize (clipped (α i) (β i)) (γ i)) := by
  have h : Computes (Null M)
      (fun x => count (clipped (α (lo x)) (β (lo x)) (hi x))) := by
    apply countLevelPC (T:=fun x => clipped (α (lo x)) (β (lo x)) (hi x))
      _ (b.ap ident.left) (fun _ _ t => t.1)
    exact (levelPC (b.ap ident.left.left) ident.right).both
      (Representation.maskPC (a.ap ident.left.left) (ident.left.right.pair ident.right))
  exact (sumPC (b:=fun i => rowCount (clipped (α i) (β i))) c h).cong
    (fun i => (rows_total (clippedD _ _) (fun _ _ t => t.1) (γ i)).symm)

theorem meshPC (a : Computes (Null M) α) : Computes (Null M) (fun i => mesh (α i)) :=
  (a.add a.succ).succ.succ

end RR.Internal.Cubical
