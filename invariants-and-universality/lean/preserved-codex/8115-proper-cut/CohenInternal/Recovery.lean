import CohenInternal.Effective
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenInternal
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}

/-- At the least exponent witnessing positive mass, one prefix isolates
the true path from every eventually large competitor. -/
theorem isolated (v : Runs e (join V s) B) (u : positive e d V B G l) :
    ∃ p m, positive e d V B G p ∧ ∀ (y : Real M) (j t : N M), m ≤ j →
      Agree y G m → tailShare e d V B y p j t → Agree y G j := by
  obtain ⟨p,g,h⟩ := Machine.least (P:=positive e d V B G)
    ((positiveD e d V B G) (Num.norm (IU823FO.V.root M))) ⟨l,u⟩
  rcases casesN p with rfl|⟨q,rfl⟩
  · refine ⟨0,0,g,?_⟩
    intro y j t _ _ a
    obtain ⟨r,b⟩ := g j
    exact full_unique v (a (plus t r) (leP _ _)) (b _ (leQ _ _))
  have bad : ¬ positive e d V B G q := h q (next _)
  obtain ⟨m,cap⟩ : ∃ m, ∀ r, ¬ tailShare e d V B G q m r := by
    simpa [positive] using bad
  refine ⟨S q,m,g,?_⟩
  intro y j t le ag a
  obtain ⟨r,b⟩ := g j
  apply Classical.byContradiction
  intro hn
  apply cap (plus t r)
  intro k hk
  exact share_double le ag hn (a k (ll (leP _ _) hk)) (b k (ll (leQ _ _) hk))

def offer (e d : N M) (V B : Real M) (l w i p : N M) :=
  InCyl (sample (lo p)) w ∧
    tailShare e d V B (sample (lo p)) l (plus (lo w) (S i)) (hi p)

theorem offerPC (e d : N M) (V B : Real M) (l w : N M) :
    Check (bit (jump (jump (join V B)))) (fun z => offer e d V B l w (lo z) (hi z)) :=
  (inCylPC ident.right.left (kon w)).both
    (tailPC e d (Digits.fixed (join_l V B)) (Digits.fixed (join_r V B))
      (Digits.word ident.right.left) (kon l) ((kon (lo w)).add ident.left.succ) ident.right.right)

theorem path_reduction (v : Runs e (join V s) B) (u : positive e d V B G l) :
    TLe G (jump (jump (join V B))) := by
  obtain ⟨p,m,g,unique⟩ := isolated v u
  have all (i : N M) : ∃ z, offer e d V B p (Cyl G m) i z := by
    let k := plus m (S i)
    obtain ⟨t,a⟩ := g k
    refine ⟨cp (Cyl G k) t,?_⟩
    simp only [offer,lo_cp,hi_cp,Cyl,lo_tab]
    have j : lo (Cyl G m) ≤ k := by rw [Cyl,lo_tab];exact leP _ _
    exact ⟨(own G m).transfer ((sample_agrees G k).mono j),a.change (sample_agrees G k)⟩
  obtain ⟨f,hf,hg⟩ := choose_check (P:=offer e d V B p (Cyl G m)) (offerPC _ _ _ _ _ _) all
  apply (samplePC hf.left ident).cong
  intro i
  obtain ⟨a,b⟩ := hg i
  rw [show lo (Cyl G m) = m from lo_tab _ _] at b
  exact unique _ _ _ (leP _ _) (flip (agreeCyl a)) b i (tll (next _) (leQ _ _))

theorem positive_recovery (v : Runs e (join V s) B)
    (rnd : MartinLof (jump (jump V)) s) (u : positive e d V B G l) :
    TLe G (join (jump (jump V)) B) :=
  (path_reduction v u).trans (double_jump_bound ((programs _ _).mpr ⟨e,v⟩) rnd)

theorem failure_often (v : Runs e (join V s) B) (rnd : MartinLof (jump (jump V)) s)
    (bad : ¬ TLe G (join (jump (jump V)) B)) (l : N M) :
    ∃ j, ∀ j' ≥ j, ∀ m, ∃ k, m ≤ k ∧ ¬share e d V B G l k j' := by
  have r : ¬ positive e d V B G l := fun u => bad (positive_recovery v rnd u)
  obtain ⟨j,a⟩ : ∃ j, ∀ m, ¬tailShare e d V B G l j m := by simpa [positive] using r
  refine ⟨j,?_⟩
  intro j' h m
  have b : ¬ tailShare e d V B G l j' m := fun p => a m (p.shorter h)
  simpa [tailShare] using b

end CohenInternal
