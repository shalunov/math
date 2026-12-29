import RR.ModelGridEvent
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

theorem show_test (u : Computes (Null M) α) : Test (fun i B => Shows (α i) B) :=
  Test.every (F:=fun i j B => bit B (look (α i) j) = 1)
    (test_bit ((u.ap ident.left).look ident.right)) u.left

theorem brief_test (p : Op M) (a : Computes (Null M) α) (b : Computes (Null M) β)
    (c : Computes (Null M) γ) :
    Test (fun i B => Brief p B (α i) (β i) (sample (γ i))) := by
  let P := fun i z B => Shows (lo z) B ∧ localRule p (β i) (lo z) (α i) (γ i) (hi z)
  have t := Test.ex (F:=P) ((show_test ident.right.left).both
    (test_check (localPC p (b.ap ident.left) ident.right.left (a.ap ident.left)
      (c.ap ident.left) ident.right.right)))
  apply t.congr
  intro i B
  constructor
  · rintro ⟨z,s,u,v⟩
    exact ⟨hi z,⟨u,fun j d => evidence_sound s _ _ (v j d).2⟩,fun j d => (v j d).1⟩
  intro h
  obtain ⟨w,m,y⟩ := packed B (β i)
  obtain ⟨z,u⟩ := (local_iff p (α i) (γ i) m y).mpr h
  exact ⟨cp w z,by simp only [P,lo_cp,hi_cp]; exact ⟨m,u⟩⟩

def sheet (n h m x z : N M) := Cyl (fill (sample (lo x)) (sample z) (S m) h) n

theorem sheetPC (a : Computes (Null M) α) (b : Computes (Null M) β)
    (c : Computes (Null M) γ) (d : Computes (Null M) δ) (e : Computes (Null M) ε) :
    Computes (Null M) (fun i => sheet (α i) (β i) (γ i) (δ i) (ε i)) := by
  apply Computes.tab (r:=fun i => bit (fill (sample (lo (δ i))) (sample (ε i)) (S (γ i)) (β i))) a
  have y := (Check.eq ident.right ((c.ap ident.left).succ.pair ident.right.right)).both
    (Check.lt ident.right.right (b.ap ident.left))
  exact (y.choose (samplePC (e.ap ident.left) ident.right.right)
    (samplePC (d.ap ident.left).left ident.right)).cong (fun i => (fill_spec _ _ _ _ _).symm)

theorem event_test (u : Computes (Null M) ζ) (a : Computes (Null M) α) (b : Computes (Null M) β)
    (c : Computes (Null M) γ) (d : Computes (Null M) δ) (e : Computes (Null M) ε) :
    Test (fun i B => event B (ζ i) (α i) (β i) (γ i) (δ i) (ε i)) := by
  let F := fun i w B => lo w ≤ α i ∧
    Brief (pull (reader M)) B (cp (ev (ζ i)) w) (α i)
      (sample (sheet (α i) (β i) (γ i) (δ i) (ε i))) ∧ InCyl (sample (hi (δ i))) w
  have h := (test_check (Check.le ident.right.left (a.ap ident.left))).both
    ((brief_test (pull (reader M)) (((u.add u).ap ident.left).pair ident.right)
      (a.ap ident.left) ((sheetPC a b c d e).ap ident.left)).both
      (test_check (inCylPC (d.ap ident.left).right ident.right)))
  apply (Test.ex (F:=F) h).congr
  intro i B
  rw [event_iff]
  apply exists_congr
  intro w
  have r := agreeCyl (sample_mem (sheet (α i) (β i) (γ i) (δ i) (ε i)))
  exact and_congr_right (fun _ => and_congr_left (fun _ =>
    ⟨fun y => brief_transfer y (refl _) (fun _ q => (r _ q).symm),
      fun y => brief_transfer y (refl _) r⟩))

end RR.Internal.Cubical
