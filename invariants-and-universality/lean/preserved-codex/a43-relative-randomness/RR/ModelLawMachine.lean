import RR.ModelMeshInhabited
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Energy
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {P Q : N M → Prop} {a b c d x y z w k n h t : N M} {f g : Fn M}
variable {C U : N M → N M → Prop} {m j₀ l r : N M}

variable {α β γ δ : Fn M}

theorem sumPC {b : N M → Fn M} (p : Computes (Null M) α)
    (q : Computes (Null M) (fun i => b (lo i) (hi i))) :
    Computes (Null M) (fun i => accum (b i) (α i)) := by
  have u := (q.ap (ident.left.pair ident.right.left)).cong
    (b:=fun i => b (lo i) (lo (hi i))) (fun _ => by simp only [lo_cp,hi_cp])
  exact loop (s:=fun i => addRow (b i)) p (kon _) (ident.right.right.add u)

theorem timesPC (u : Computes (Null M) α) (v : Computes (Null M) β) :
    Computes (Null M) (fun i => times (α i) (β i)) :=
  sumPC (b:=fun i _ => α i) v (u.ap ident.left)

def clipped (w h i z : N M) := Level h z ∧ sectionAt w i z

theorem clippedD (w h : N M) : SeqDef M (clipped w h) :=
  fun a b => (levelD (Num.const h) b).and (sectionD w a b)

theorem termPC (u : Computes (Null M) α) (v : Computes (Null M) β)
    (a : Computes (Null M) γ) (b : Computes (Null M) δ) :
    Computes (Null M) (fun i => term (clipped (α i) (β i) (γ i)) (δ i)) := by
  have t (z : N M) : Computes (Null M)
      (fun i => count (signed (clipped (α i) (β i) (γ i)) (δ i) z)) :=
    countLevelPC (T:=fun i => signed (clipped (α i) (β i) (γ i)) (δ i) z)
      (((levelPC (v.ap ident.left) ident.right).both
        (Representation.maskPC (u.ap ident.left) ((a.ap ident.left).pair ident.right))).both
          (Check.eq (samplePC ident.right (b.ap ident.left)) (kon z))) v (fun _ _ s => s.1.1)
  have d := ((t 1).cut (t 0)).add ((t 0).cut (t 1))
  exact timesPC d d

def weightsTable (w h n : N M) := tab n (fun i => tab h (term (clipped w h i)))

def answerLaw (w h d : N M) :=
  cp (plus (plus d h) h) (cp (reserve (clipped w h) h (pow d)) (weightsTable w h (pow d)))

/-- The grid-normalized atomic law is computed with blank oracle. The
output is (denominator exponent, residue, table of atom weights). -/
theorem lawPC (u : Computes (Null M) α) (v : Computes (Null M) β)
    (a : Computes (Null M) γ) :
    Computes (Null M) (fun i => answerLaw (α i) (β i) (γ i)) := by
  have z := termPC (u.ap ident.left.left) (v.ap ident.left.left)
    ident.left.right ident.right
  have n := shiftPC (kon 1) a
  have c := sumPC (b:=fun i j => accum (term (clipped (α i) (β i) j)) (β i))
    n (sumPC (b:=fun i => term (clipped (α (lo i)) (β (lo i)) (hi i))) (v.ap ident.left) z)
  have t := Computes.tab (r:=fun i j => tab (β i) (term (clipped (α i) (β i) j)))
    n (Computes.tab (r:=fun i => term (clipped (α (lo i)) (β (lo i)) (hi i))) (v.ap ident.left) z)
  exact ((a.add v).add v).pair ((((shiftPC (shiftPC n v) v).cut c)).pair t)

theorem encoded_law (w h d : N M) :
    let t := answerLaw w h d
    lo t = plus (plus d h) h ∧
    plus (energy (clipped w h) h (pow d)) (lo (hi t)) = pow (lo t) ∧
    lo (hi (hi t)) = pow d ∧ ∀ i, i < pow d →
      lo (look (hi (hi t)) i) = h ∧ ∀ k, k < h →
      look (look (hi (hi t)) i) k = square (coefficient (clipped w h) i k) := by
  simp only [answerLaw,lo_cp,hi_cp,weightsTable,lo_tab,true_and]
  have u : SeqDef M (clipped w h) := clippedD w h
  have e : Inside (fun i => tab h (term (clipped w h i))) :=
    (Computes.tab (r:=fun i => term (clipped w h i)) (kon h)
      (termPC (kon w) (kon h) ident.left ident.right)).1
  refine ⟨(normalized u (fun _ _ s => s.1) _).trans (dyadic_volume _ _),fun i l => ?_⟩
  rw [look_tab e l,lo_tab]
  exact ⟨rfl,fun k t => look_tab (term_in (u.row _)) t⟩

end RR.Internal.Energy
