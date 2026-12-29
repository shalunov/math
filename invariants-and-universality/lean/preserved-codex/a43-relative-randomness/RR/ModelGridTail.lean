import RR.ModelWriteCuts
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

/-- The outside horizon and the fresh column depth may both be
increased after the positive event and the rounded list have been fixed.
This permits a later common refinement of internal clopen answers. -/
theorem broken_tail (w : Inside u) (s : Small E) (r : ∀ x, ¬AllOpen E x → Single (focus p) R x)
    (good : Saving u l precision V R T p)
    (bad : Persistent B R T q (focus p) k n) :
    ∃ H, ∀ h, H ≤ h → BrokenGrid B q u l V k n h := by
  obtain ⟨H,e⟩ := cutoff (T:=T) s r n (mesh n)
  refine ⟨H,fun h l v d nd hd f g a b t o => ?_⟩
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
    w a b t o hm (tll j (leP _ _)) s mn (fun x y => tll (((e x).resolve_left (fun b => y (stage_mono l _ b))) _ j) l) cl
  apply Classical.or_iff_not_imp_left.mpr
  intro err
  have p₀ := z₀ c₀ sub ((total _ _).resolve_right err)
  have q₀ := (total _ _).resolve_left (fun y => p₀ y i)
  exact ⟨q₀,fun _ y _ => (total _ _).resolve_left (fun r => nlt (below_ball mass aa y r) q₀)⟩

open Chart OpenMass
variable {B b U W R D E H : Real M} {q p : Op M} {k : N M} {u l : Fn M}
variable {g : Real M → Real M} {V : N M → Real M}

theorem counts_tail
    (v : ∀ x, ¬AllOpen D x → Names B q x) (d : Small D)
    (e : ∀ x, ¬AllOpen E x → ¬AllOpen D x)
    (z : ∀ x, ¬AllOpen E x → TLe (name B q x) (g x))
    (s : ¬Thin (fun x => ¬AllOpen E x ∧ Recovers g R x) k)
    (bad : ¬∃ x r, ¬AllOpen E x ∧ TLe r (g x) ∧ MartinLof (name B q x) r)
    (w : Inside u) (a : Small H) (y : ∀ x, ¬AllOpen H x → Single (focus p) R x)
    {t : Real M} (j : Saving u l precision V R t p) :
    ∃ n H, S (S k) ≤ n ∧ ∀ h, H ≤ h → BrokenGrid B q u l V (S (S k)) n h := by
  let L := S (S k)
  obtain ⟨T,o,b⟩ := timed_code B R q (focus p) L
  have f : ∀ x, ¬AllOpen D x → readings q B x = Listing.graph (name B q x) :=
    fun x w => (name_reads (v _ w)).1
  have p₀ : ∃ n, pow n < stretch (charge T (ev L) n) (S k) := by
    apply Classical.byContradiction
    intro r
    exact bad (from_finite_counts (a:=name B q)
      (fun x i => (name_reads (v x (e x i))).2.2) z s (fun x i => f x (e x i))
      (outside_small a y _) (o (ev L)) (fun n => (total _ _).resolve_right (fun b => r ⟨n,b⟩)))
  obtain ⟨n,m⟩ := p₀
  have B₀ := budget_everywhere d f
  have c := consistency a y
  have l₀ := (grid_obstruction B₀ c (b _ _) m).1
  obtain ⟨h,r⟩ := broken_tail w a y j (persist_clean B₀ c l₀ (fun x i => (b _ _ x i).2) m)
  exact ⟨n,h,l₀,r⟩

end RR.Internal.Rounding
