import IU873BaseVotes
/-! Termination and correctness of the parameter search with a fixed
closed piece and its density cylinder. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU873.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 4800
variable {o : Fn M} {a b c d e f g : Fn M}
variable {Γ : Type u} {A : Ctx M Γ} {i j k t v w : Γ → N M} {x : Γ → Real M}

variable {W B r a₀ : Real M} {p i v m n τ : N M}
theorem deficit {a b t : N M} (e : 0 < t) (h : plus (plus b b) (plus b b) ≤ t)
    (z : t ≤ plus a b) : t < plus a a := by
  have l : plus b b < t := by
    rcases split_lt 0 (plus b b) with u|u
    · have g := strictR (plus b b) u
      rw [p0] at g
      exact tll g h
    exact llt u e
  exact llt z (majority_one (tll l z) (refl b))

theorem win_later {i v m n τ : N M} (l : m ≤ n)
    (e : pow m < stretch (strength B p τ i v m) (S (lo τ))) :
    pow n < stretch (strength B p τ i v n) (S (lo τ)) := by
  obtain ⟨j,rfl⟩ := apart l
  have a := size_mono (backingR B p τ i v m) (backingR B p τ i v (plus m j)) (plus m j)
    (fun a h => ⟨ll h.1 l,h.2.1,report_mono _ _ _ _ l a h.2.2⟩)
  rw [size_scale (backingR _ _ _ _ _ _) (backingL _ _ _ _ _ _)] at a
  have h := stretch_lt j e
  rw [stretch_swap (strength _ _ _ _ _ _)] at h
  unfold pow
  rw [stretch_assoc]
  exact tll h (stretch_mono _ a)

theorem cylinder_back (x : ¬ OpenAt W 0 a₀) (l : n ≤ m) (a : Real M)
    (t : InCyl a (Cyl a₀ n)) (u : stage W 0 m a) : part W n (Cyl a₀ n) m a :=
  ⟨ll (.inl (lo_tab _ _)) l,t,u,(stageL W 0 n).neg _ _ (agreeCyl t)
    (fun h => x (stage_open _ h))⟩

theorem quarter (d : DenseWord W (S 1) n τ) (m : N M) :
    let b := stretch (size (part W n τ m) m) (lo τ)
    plus (plus b b) (plus b b) ≤ pow m := by
  have e := d m
  rw [oneS,ps,ps,p0,stretch_s,stretch_s] at e
  exact e

theorem true_win (x : ¬ OpenAt W 0 a₀) (d : DenseWord W (S 1) n (Cyl a₀ n))
    (h : ∀ a, ¬ OpenAt W 0 a → ∀ i, padded (join B a) p i = bit r i)
    (i : N M) : ∃ j, Win B p (Cyl a₀ n) i j := by
  obtain ⟨m,l,u⟩ := uniform_report h i n
  let τ := Cyl a₀ n
  have w : lo τ ≤ m := ll (.inl (lo_tab _ _)) l
  have t : Region M (part W n τ m) := fun a => partD W n (Num.const _) (Num.const _) a
  have z : Region M (windows M τ m) := fun a => inCylD a (Num.const _)
  have b : Region M (backing B p τ i (bit r i) m) := backingR _ _ _ _ _ _
  have f : size (windows M τ m) m ≤ plus (strength B p τ i (bit r i) m)
      (size (part W n τ m) m) := by
    apply union_count (size_card z m) (size_card b m) (size_card t m)
      (slice_local b m) (slice_local t m)
    rintro _ ⟨a,rfl,q⟩
    exact (u a).symm.imp (fun v => ⟨a,rfl,w,q,v⟩) (fun v => ⟨a,rfl,cylinder_back x l a q v⟩)
  have v := stretch_mono (lo τ) f
  rw [window_size w,stretch_add] at v
  refine ⟨cp (bit r i) m,?_⟩
  rw [Win,lo_cp,hi_cp,stretch_s]
  exact ⟨w,deficit (pow_pos m) (quarter d m) v⟩

theorem win_right (x : ¬ OpenAt W 0 a₀) (d : DenseWord W (S 1) n (Cyl a₀ n))
    (h : ∀ a, ¬ OpenAt W 0 a → ∀ i, padded (join B a) p i = bit r i)
    (i j : N M) (v : Win B p (Cyl a₀ n) i j) : lo j = bit r i := by
  apply byContradiction
  intro f
  obtain ⟨m,l,u⟩ := uniform_report h i (hi j)
  let τ := Cyl a₀ n
  have t : n ≤ m := ll (.inl (lo_tab _ _).symm) (ll v.1 l)
  have z : Region M (part W n τ m) := fun a => partD W n (Num.const _) (Num.const _) a
  have b : strength B p τ i (lo j) m ≤ size (part W n τ m) m := by
    apply size_mono (backingR _ _ _ _ _ _) z
    intro a e
    apply cylinder_back x t a e.2.1
    apply (u a).resolve_right
    intro q
    exact f (((found_iff _ _ _ _ _).mp e.2.2).2.2.symm.trans
      ((found_iff _ _ _ _ _).mp q).2.2)
  have y := stretch_mono (lo τ) b
  have o := win_later l v.2
  rw [stretch_s] at o
  exact nlt (ll (leP _ _) (quarter d m)) (tll o (sum_mono y y))

end IU873.Machine
