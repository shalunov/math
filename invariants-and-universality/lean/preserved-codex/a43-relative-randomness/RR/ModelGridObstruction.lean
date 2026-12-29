import RR.ModelGridCorrelation
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Joint Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {B R T E : Real M} {q p : Op M} {n k h d m a : N M} {l u f g : Fn M}
variable {V : N M → Real M}

theorem precision_inside (M : Model.{u}) : Computes (Null M) (precision (M:=M)) :=
  (ident.add ident.succ).succ.add (ident.add ident.succ).succ

def FailsMesh (B : Real M) (q : Op M) (f g u : Fn M) (V : Real M)
    (k n m h d j l : N M) :=
  let U := testRow B q f g k n m h
  let N₀ := pow (plus d n)
  ∀ C, SeqDef M C → (∀ i w, C i w → U i w) →
    stretch N₀ h < stretch (gridSize (no U C) N₀) (mesh m) ∨
      (stretch (stretch N₀ h) h < stretch (ballEnergy C u j h N₀) (precision m) ∧
        ∀ e, e < l → ∀ s, times (charge V (cp j e) s) (stretch (stretch N₀ h) h) <
          stretch (ballEnergy C u j h N₀) s)

def BrokenGrid (B : Real M) (q : Op M) (u l : Fn M) (V : N M → Real M) (k n h : N M) :=
  ∀ v d, n ≤ d → extent (S n) h ≤ d →
    ∀ f g, Inside f → Inside g → Lists (Level (S d)) (pow (S d)) f →
      Lists (Outside (S d) (plus n v)) (pow (plus (S d) (plus n v))) g →
      ∃ m, k ≤ m ∧ m < n ∧ ∃ j a b, a < pow b ∧
        Ceiling (V m) (l m) j (plus (precision m) b) a ∧
        FailsMesh B q f g u (V m) (ev k) (plus n v) m h (S d) j (l m)

/-- The quantified grids are inhabited at all refinements. -/
theorem grids_exist (d n : N M) :
    ∃ f g, Inside f ∧ Inside g ∧ Lists (Level d) (pow d) f ∧
      Lists (Outside d n) (pow (plus d n)) g := by
  obtain ⟨w,y⟩ := level_count d
  obtain ⟨g,a,b⟩ := outside_list d n
  exact ⟨_,_,fnVal M w,a,y,b⟩

theorem broken (w : Inside u) (s : Small E) (r : ∀ x, ¬AllOpen E x → Single (focus p) R x)
    (good : Saving u l precision V R T p)
    (bad : Persistent B R T q (focus p) k n) :
    ∃ h, BrokenGrid B q u l V k n h := by
  obtain ⟨h,e⟩ := cutoff (T:=T) s r n (mesh n)
  refine ⟨h,fun v d nd hd f g a b t o => ?_⟩
  obtain ⟨y,z⟩ := apart (ll nd (.inr (next _)))
  have u₀ : ∃ m, k ≤ m ∧ m < n ∧
      Discrepancy B R T q (focus p) f (ev k) (plus n v) (S d) m := by
    rw [z] at t ⊢
    exact persistent_discrepancy bad v y a t
  obtain ⟨m,c,j,i⟩ := u₀
  obtain ⟨x,A,D,aa,mass,cl⟩ := good m
  have hm : extent (S m) h ≤ d := ll (monoS (cpMono (monoS (.inr j)) (refl _))) hd
  have mn : mesh m ≤ mesh n := monoS (monoS (sum_mono (.inr j) (monoS (.inr j))))
  refine ⟨m,c,j,x,A,D,aa,mass,?_⟩
  intro C c₀ sub
  have z₀ := grid_decorrelation (C:=C) (B:=B) (q:=q) (k:=ev k) (p:=p) (R:=R) (T:=T)
    w a b t o hm (tll j (leP _ _)) s mn (fun _ y => ((e _).resolve_left y) _ j) cl
  apply Classical.or_iff_not_imp_left.mpr
  intro err
  have p₀ := z₀ c₀ sub ((total _ _).resolve_right err)
  have q₀ := (total _ _).resolve_left (fun y => p₀ y i)
  exact ⟨q₀,fun _ y _ => (total _ _).resolve_left (fun r => nlt (below_ball mass aa y r) q₀)⟩

end RR.Internal.Rounding
