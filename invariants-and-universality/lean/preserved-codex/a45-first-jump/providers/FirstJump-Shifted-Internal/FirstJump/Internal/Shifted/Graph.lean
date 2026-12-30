import FirstJump.Internal.Shifted.Strict
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open RR.Internal.Chart RR.Internal.Consumer Computes
variable {B b X Y r s t a c m : Real M} {n v k₀ : N M}


open Listing.Lottery.Shift.Energy
variable {T : Real M}

def chartWord (B : Real M) := Fits (fun i _ => bit B i = 1)

theorem chartCode (B c : Real M) :
    Names B c ↔ ∀ n, chartWord B (Cyl c n) := by
  have y (i : N M) : bit B i = 1 ↔ ∃ _ : N M, bit B i = 1 :=
    ⟨fun h => ⟨0,h⟩,fun t => t.elim fun _ h => h⟩
  constructor
  · rintro ⟨r,a,rfl,v⟩
    exact (fits_iff (T:=fun i _ => bit B i = 1) y r a).mp v
  obtain ⟨r,a,rfl⟩ := join_surj c
  exact fun v => ⟨_,_,rfl,(fits_iff (T:=fun i _ => bit B i = 1) y r a).mpr v⟩

theorem projected_names (b B m : Real M) :
    K b (Names B) m ↔ ∀ n, projected b (chartWord B) (Cyl m n) :=
  project_iff (chartCode B)
    (fitsPC (T:=fun i _ => bit B i = 1) (Check.eq (Computes.ap (TLe.refl B) ident.left) (kon 1)))

def query (z i : N M) := request (Cyl (sample (lo i)) (lo (hi i)))
  (lo (hi (hi i))) (lo (hi (hi (hi i)))) z

theorem queryPC (z : N M) : Computes (Listing.Null M) (query z) :=
  askPC ident.right.right.left (kon z)
    (prefixEvenPC (Joint.prefix_check (O:=Listing.blank M) ident.left ident.right.left)
      ident.right.right.right.left) ident.right.right.right.left

theorem query_bound (n z : N M) :
    ∃ k, ∀ v j q, Level n v → j < n → q < j →
      request (Cyl (sample v) j) (lo q) (lo (hi q)) z < k := by
  obtain ⟨k,t⟩ := finite_bound (queryPC z).1 (S (cp (lastWord n) (cp n n)))
  refine ⟨S k,fun v j q a b c => ltS.mpr ?_⟩
  have w := t (cp v (cp j q)) (ltS.mpr (cpMono (level_le _ _ a)
    (cpMono (.inr b) (.inr (trans c b)))))
  simpa only [query,lo_cp,hi_cp] using w

theorem backward_fit (n : N M) :
    ∃ k, ∀ B T, Refines k B T → ∀ v, Level n v →
      ∀ j, j < n → chartWord T (Cyl (sample v) j) → chartWord B (Cyl (sample v) j) := by
  obtain ⟨k,g⟩ := query_bound n 0
  obtain ⟨l,t⟩ := query_bound n 1
  refine ⟨plus k l,fun _ _ p v a j b h q c w => ?_⟩
  have y := h q c w
  rw [Cyl,lo_tab] at c
  exact ⟨fun z => y.1 (p _ (tll (g v j q a b c) (leP _ _)) z),
    fun z => y.2 (p _ (tll (t v j q a b c) (leQ _ _)) z)⟩

/-- Openness of the complement in the base, positive-coordinate
and output topologies, obtained from one finite cover of the fiber. -/
theorem closed_graph (h : ¬K b (Names B) m) :
    ∃ k, ∀ b' T m', Agree b b' k → Refines k B T → Agree m m' k →
       ¬K b' (Names T) m' := by
  obtain ⟨n,g⟩ := Classical.not_forall.mp (mt (projected_names b B m).mpr h)
  obtain ⟨k,p⟩ := backward_fit n
  refine ⟨plus n k,fun b' T m' l t u y => g ?_⟩
  have e := u.mono (leP n k)
  have x := (projected_names _ _ _).mp y n
  rw [←cyl_eq e] at x
  unfold projected at x ⊢
  rw [show lo (Cyl m n) = n from lo_tab _ _] at x ⊢
  obtain ⟨v,a,c,q,w⟩ := x
  refine ⟨v,a,c,fun i j => p B T (fun _ r => t _ (tll r (leQ _ _))) v c i j (q i j),?_⟩
  exact fun z => w ((Joint.same_stage (join_window (l.mono (leP n k))
    (fun _ _ => rfl)) _ _).mp z)

theorem upper_open (h : K b (Names B) m → False) (x : Real M)
    (f : Real M → Real M) (G : Real M → Real M)
    (u : f x = b) (v : G x = B)
    (d : ∀ n, ∃ l, ∀ y, Agree x y l → Agree b (f y) n ∧ Refines n B (G y)) :
    ∃ k, ∀ y m', Agree x y k → Agree m m' k → ¬ K (f y) (Names (G y)) m' := by
  subst b B
  obtain ⟨k,q⟩ := closed_graph h
  obtain ⟨l,t⟩ := d k
  exact ⟨plus l k,fun y m' r s => q _ _ m' (t y (r.mono (leP _ _))).1
    (t y (r.mono (leP _ _))).2 (s.mono (leQ _ _))⟩

end FirstJump.Internal.Shifted
