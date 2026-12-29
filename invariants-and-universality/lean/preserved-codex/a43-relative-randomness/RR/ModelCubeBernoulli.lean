import RR.ModelCubeRank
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

def number (n w : N M) := rank (sample w) n

theorem number_in (n : N M) : Inside (number n) :=
  graph_exists (rankD (sampleD (Num.norm (V.root _))) (Num.const _))

theorem number_cyl (X : Real M) (n : N M) : number n (Cyl X n) = rank X n :=
  (rank_agree (agreeCyl (sample_mem _))).symm

theorem number_inj (x y : N M) (a : Level n x) (b : Level n y)
    (v : number n x = number n y) : x = y := by
  obtain ⟨r,rfl⟩ := a
  obtain ⟨s,rfl⟩ := b
  rw [number_cyl,number_cyl] at v
  exact rank_inj v

theorem number_onto (v : a < pow n) : ∃ w, Level n w ∧ number n w = a := by
  let P := fun i => ∃ w, Level n w ∧ number n w = i
  have e : Card P (pow n) := (level_count _).map (number_in _) number_inj (fun _ => Iff.rfl)
  apply Classical.byContradiction
  intro s
  have b := e.insert (Q:=fun i => P i ∨ i = a) (x:=a) s (fun _ => Iff.rfl)
  have h : S (pow n) ≤ pow n := by
    apply b.subset (segment_card _)
    rintro i (⟨w,_,rfl⟩|rfl)
    · exact rank_bound _ _
    exact v
  exact ir _ (Sle.mp h)

/-- The binary interval [0,q) is marked by all words whose right endpoint
does not exceed a certified lower endpoint of q at the same precision. -/
def Scheme (U : Real M) (a : N M) (g : Fn M) (i : N M) :=
  ∀ w, Mark U a w ↔ number (lo w) w < lo (g (cp i (lo w)))

variable {U : Real M}

theorem rank_hit (s : Scheme U a g i₀) (l : Level n w)
    (h : number n w < lo (g (cp i₀ n))) : Hit U a n w := by
  obtain ⟨r,rfl⟩ := l
  have b : lo (Cyl r n) = n := lo_tab _ _
  exact ⟨r,rfl,Cyl r n,.inl b,(s _).mpr (by rw [b];exact h),own r n⟩

theorem charge_lower (s : Scheme U a g i₀) (c : Cube g) (n : N M) :
    lo (g (cp i₀ n)) ≤ charge U a n := by
  let P := fun i => ∃ w, Hit U a n w ∧ number n w = i
  have b : Card P (charge U a n) := (hit_count _ _ _).map (number_in _)
    (fun x y u v => number_inj _ _ (hit_level u) (hit_level v)) (fun _ => Iff.rfl)
  apply (segment_card _).subset b
  intro i t
  obtain ⟨w,l,rfl⟩ := number_onto (tll t (c _ _))
  exact ⟨w,rank_hit s l t,rfl⟩

theorem rank_upper (s : Scheme U a g i₀) (b : Brackets g) (h : Hit U a n w) :
    number n w < hi (g (cp i₀ n)) := by
  obtain ⟨r,rfl,x,y,m,p⟩ := h
  have c := b.coherent i₀ (lo x) n
  have e := rank_agree ((sample_mem x).same p)
  have z := (s x).mp m
  unfold number at z
  rw [e] at z
  obtain ⟨v,t⟩ := apart y
  rw [number_cyl,t]
  apply tll (rank_grow r z v)
  apply cancel_stretch (n:=lo x)
  rw [stretch_swap,← stretch_assoc]
  rw [t] at c;exact c

theorem charge_upper (s : Scheme U a g i₀) (b : Brackets g) (n : N M) :
    charge U a n ≤ hi (g (cp i₀ n)) :=
  (hit_count _ _ _).le (segment_card _) (number_in _)
    (fun _ p => rank_upper s b p) (fun _ _ u v => number_inj _ _ (hit_level u) (hit_level v))

end RR.Internal.Cubical
