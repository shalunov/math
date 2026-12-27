import IU881Words
/-! Internal pigeonhole, comparison and finite choice, with witnesses
represented by actual objects read on the indicated domain. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}


def inj (M : Model.{u}) (X Y f : M.obj) :=
  (∀ x, M.mem x X → M.mem (read M f x) Y) ∧
  ∀ x y, M.mem x X → M.mem y X → read M f x = read M f y → x = y

def fits (M : Model.{u}) (X Y : M.obj) := ∃ f, inj M X Y f

def missesOne (M : Model.{u}) (X Y : M.obj) :=
  ∃ f, inj M X Y f ∧ ∃ y, M.mem y Y ∧ ∀ x, M.mem x X → read M f x ≠ y

theorem injD (x : V A f) (y : V A g) (z : V A h) :
    D A (fun t => inj M (f t) (g t) (h t)) := by
  unfold inj; sets881

theorem fitsD (x : V A f) (y : V A g) :
    D A (fun t => fits M (f t) (g t)) := by unfold fits inj; sets881

theorem inj_graph (X Y : M.obj) {u : M.obj → M.obj}
    (v : V (base M) u) (ran : ∀ w, M.mem w X → M.mem (u w) Y)
    (one : ∀ w t, M.mem w X → M.mem t X → u w = u t → w=t) :
    inj M X Y (graphOn M X u) := by
  exact ⟨fun w h => by rw [rd_graph v h]; exact ran _ h,fun w t a b h => by
    rw [rd_graph v a,rd_graph v b] at h; exact one _ _ a b h⟩

theorem extend_graph (M : Model.{u}) (X w f y : M.obj) :
    ∃ g, read M g w = y ∧ ∀ x, M.mem x X → x ≠ w → read M g x = read M f x := by
  let t := fun x => if x = w then y else read M f x
  have d : V (base M) t := by unfold t; apply V.ite <;> fo
  refine ⟨graphOn M (tag M X w) t,?_,fun x hx ne => ?_⟩
  · rw [rd_graph d (tag_mem.mpr (.inr rfl)),show t w = y from ite_eq_left rfl]
  · rw [rd_graph d (tag_mem.mpr (.inl hx))]
    exact ite_eq_right ne

theorem compare (n : N M) (X Y : M.obj) (s : M.sub X (words n)) :
    fits M X Y ∨ missesOne M Y X := by
  apply word_ind n (p:=fun U => fits M U Y ∨ missesOne M Y U) X s
  · intro Γ A g v; unfold fits missesOne inj; sets881
  · exact .inl ⟨M.empty,fun _ h => (M.empty_spec _ h).elim,
      fun _ _ h => (M.empty_spec _ h).elim⟩
  · rintro W w _ _ out (⟨f,hf⟩|⟨f,hf,_⟩)
    · by_cases h : ∃ y, M.mem y Y ∧ ∀ x, M.mem x W → read M f x ≠ y
      · obtain ⟨y,hy,ny⟩ := h
        obtain ⟨g,e,a⟩ := extend_graph M W w f y
        have b (x) (hx : M.mem x W) : read M g x = read M f x :=
          a x hx (fun p => out (p ▸ hx))
        refine .inl ⟨g,⟨fun x hx => ?_,fun x t ux ut h => ?_⟩⟩
        · rcases tag_mem.mp hx with hx|rfl
          · rw [b _ hx]; exact hf.1 _ hx
          · rwa [e]
        · rcases tag_mem.mp ux with hx|rfl <;> rcases tag_mem.mp ut with ht|rfl
          · exact hf.2 _ _ hx ht ((b _ hx).symm.trans (h.trans (b _ ht)))
          · exact (ny _ hx ((b _ hx).symm.trans (h.trans e))).elim
          · exact (ny _ ht ((b _ ht).symm.trans (h.symm.trans e))).elim
          · rfl
      let q := fun y => pick M.empty fun x => M.mem x W ∧ read M f x = y
      have v : V (base M) q := by unfold q; apply V.pick (V.const _); fo
      have e (y) (hy : M.mem y Y) : M.mem (q y) W ∧ read M f (q y) = y := by
        have ex : ∃ x, M.mem x W ∧ read M f x = y :=
          Classical.byContradiction fun no => h ⟨y,hy,fun x a b => no ⟨x,a,b⟩⟩
        obtain ⟨x,hx,t⟩ := ex
        have eq : q y = x := pick_spec ⟨hx,t⟩ (fun _ u => hf.2 _ _ u.1 hx (u.2.trans t.symm))
        rw [eq]; exact ⟨hx,t⟩
      refine .inr ⟨_,inj_graph Y _ v (fun y hy => tag_mem.mpr (.inl (e y hy).1))
        (fun x y hx hy u => ?_),w,tag_mem.mpr (.inr rfl),fun y hy u => ?_⟩
      · rw [← (e x hx).2,← (e y hy).2,u]
      · rw [rd_graph v hy] at u; exact out (u ▸ (e y hy).1)
    · refine .inr ⟨f,⟨fun x hx => tag_mem.mpr (.inl (hf.1 x hx)),hf.2⟩,w,
        tag_mem.mpr (.inr rfl),fun y hy u => ?_⟩
      exact out (u ▸ hf.1 y hy)

theorem full (n : N M) (X : M.obj) (s : M.sub X (words n)) :
    ∀ F, inj M X X F → ∀ y, M.mem y X → ∃ x, M.mem x X ∧ read M F x = y := by
  apply word_ind n (p:=fun U => ∀ F, inj M U U F → ∀ y,
    M.mem y U → ∃ x, M.mem x U ∧ read M F x = y) X s
  · intro Γ A g v; unfold inj; sets881
  · exact fun _ _ _ h => (M.empty_spec _ h).elim
  · intro W w _ _ out ih f hf y hy
    have a : M.mem w (tag M W w) := tag_mem.mpr (.inr rfl)
    have b (t) (h : M.mem t W) : M.mem t (tag M W w) := tag_mem.mpr (.inl h)
    by_cases t : read M f w = y
    · exact ⟨w,a,t⟩
    let q := fun x => if read M f x = w then read M f w else read M f x
    have d : V (base M) q := by unfold q; apply V.ite <;> fo
    have ne (x) (hx : M.mem x W) : read M f x ≠ read M f w :=
      fun u => out ((hf.2 _ _ (b _ hx) a u) ▸ hx)
    have g : inj M W W (graphOn M W q) := by
      apply inj_graph W W d
      · intro x hx; unfold q; split
        next h => exact (tag_mem.mp (hf.1 _ a)).resolve_right (fun u => ne x hx (h.trans u.symm))
        next h => exact (tag_mem.mp (hf.1 _ (b _ hx))).resolve_right h
      · intro x z hx hz e
        apply hf.2 _ _ (b _ hx) (b _ hz)
        unfold q at e
        split at e <;> rename_i p <;> split at e <;> rename_i l
        · exact p.trans l.symm
        · exact (ne z hz e.symm).elim
        · exact (ne x hx e).elim
        · exact e
    rcases tag_mem.mp hy with hy|rfl
    · obtain ⟨x,hx,e⟩ := ih _ g y hy
      rw [rd_graph d hx] at e
      unfold q at e; split at e
      · exact (t e).elim
      · exact ⟨_,b _ hx,e⟩
    · obtain ⟨x,hx,e⟩ := ih _ g _ ((tag_mem.mp (hf.1 _ a)).resolve_right t)
      rw [rd_graph d hx] at e
      unfold q at e; split at e
      next h => exact ⟨_,b _ hx,h⟩
      · exact (ne x hx e).elim

end IU881.Freeze
