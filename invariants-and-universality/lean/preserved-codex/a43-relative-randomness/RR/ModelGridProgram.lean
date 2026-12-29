import RR.ModelGridProposal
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
variable {τ : N M}
variable {o : Op M} {e : N M} {baseTape : Real M}

open Representation Joint
variable {B R T U X Y : Real M} {p₁ q₁ : Op M}

variable {α β γ δ ε ζ η : Fn M}

def Program (o : Op M) :=
  (∀ B τ m k d n h w l, Valid B τ m k d n h w l → Hits o B (cp τ (cp m k))) ∧
    ∀ B τ m k y, Fires o B (cp τ (cp m k)) y →
      ∃ d n h w l, d ≤ y ∧ n ≤ y ∧ h ≤ y ∧ lo y = stamp w h (plus d n) ∧
        Valid B τ m k d n h w l

theorem right_bound (x : N M) : hi x ≤ x :=
  ll (cpR _ _) (.inl (Listing.Lottery.Shift.full_pair _))

theorem grid_program (M : Model.{u}) : ∃ o : Op M, Program o := by
  obtain ⟨q,v⟩ := proposal_test M
  let input := fun i : N M => cp (cp (lo i) (lo (hi (hi i)))) (hi (hi (hi i)))
  have u : Computes (Null M) input :=
    (ident.left.pair ident.right.right.left).pair ident.right.right.right
  let o : Op M := {
    live := fun i => lo (hi i) = parcel (lo (hi (hi i))) ∧ q.live (input i)
    need := fun i => q.need (input i)
    test := (Check.eq ident.right.left (parcelPC ident.right.right.left)).both (q.test.pre u)
    asks := q.asks.ap u }
  have e (B : Real M) (i y) : Fires o B i y ↔
      lo y = parcel (lo (hi y)) ∧ Fires q B (cp i (lo (hi y))) (hi (hi y)) := by
    simp only [Fires,o,input,lo_cp,hi_cp,and_assoc]
  refine ⟨o,fun B τ m k d n h w l s => ?_,fun B τ m k y t => ?_⟩
  · let x := proposal d n h w l
    obtain ⟨z,f⟩ := (v (cp (cp τ (cp m k)) x) B).mp (by
      simp only [ValidAt,x,proposal,lo_cp,hi_cp]; exact s)
    exact ⟨cp (parcel x) (cp x z),by rw [e];simp only [lo_cp,hi_cp];exact ⟨trivial,f⟩⟩
  obtain ⟨a,b⟩ := (e _ _ _).mp t
  let x := lo (hi y)
  have s := (v (cp (cp τ (cp m k)) x) B).mpr ⟨_,b⟩
  simp only [ValidAt,lo_cp,hi_cp] at s
  have d : x ≤ y := ll (lo_le _) (right_bound _)
  have n := ll (right_bound x) d
  exact ⟨_,_,_,_,_,ll (lo_le _) d,ll (lo_le _) n,ll (lo_le _) (ll (right_bound _) n),a,s⟩

theorem program_hit (p : Program o) (a : n ≤ d) (b : n ≤ h) (u : Inside f) (v : Inside g)
    (s : Lists (Level d) (pow d) f) (t : Lists (Outside d n) (pow (plus d n)) g)
    (r : MeshPoint (testRow B (trim (reader M) n) f g (ev τ) n m h)
      (plus d n) h (mesh m) k₀) : Hits o B (cp τ (cp m k₀)) := by
  obtain ⟨w,_,sub,y⟩ := answer_exists (testRowD _ _ u v _ _ _ _) (fun _ _ a => a.1) r
  have e : clipped w h = sectionAt w := by
    funext i z
    exact propext ⟨fun t => t.2,fun t => ⟨(sub _ _ t).1,t⟩⟩
  let l := tab (pow (plus d n)) (plane f g)
  have eq (i) (j : i < pow (plus d n)) : look l i = plane f g i := look_tab (plane_in u v) j
  have q := plane_lists s t
  have z : Plane d n (look l) :=
    plane_of_inj (look_in _) (fun i j => by rw [eq _ j];exact q.has j)
      (fun i k j y r => q.1 _ _ j y (by rwa [← eq _ j,← eq _ y]))
  apply p.1 B τ m k₀ d n h w l
  refine ⟨a,b,z,by rwa [e],fun i j x r => ?_⟩
  rw [eq _ j]
  exact ((event_row _ _ _ _ _ _ _ _ _).mp (sub _ _ r.2)).2.2

end RR.Internal.Cubical
