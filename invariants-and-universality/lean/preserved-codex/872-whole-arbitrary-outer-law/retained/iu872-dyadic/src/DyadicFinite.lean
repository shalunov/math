import Proper872

/-!
Finiteness via internal induction on adjoining one member. Quantification over
closed families ranges over the structure. The induction principle below uses
separation on the internal powerset, so applies to nonstandard finite windows.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {A B C D X Y T I n K f g x y : V}

set_option maxHeartbeats 3000000

def DAdd (_h : M.Model) (A x B : V) := ∀ z, M.E z B ↔ M.E z A ∨ z = x

def DFin (A : V) :=
  ∀ F, M.E M.zero F →
    (∀ U x W, M.E U F → M.E x A → h.DAdd U x W → M.E W F) → M.E A F

theorem df_zero : h.DFin M.zero := fun _ hz _ => hz

theorem df_add (f : h.DFin A) (e : h.DAdd A x B) : h.DFin B := by
  intro F hz step
  have a := f F hz fun U y W u hy => step U y W u ((e _).mpr (.inl hy))
  exact step A x B a ((e _).mpr (.inr rfl)) e

theorem df_ind (f : h.DFin A) (P : V → Prop) (p : M.FO P) (base : P M.zero)
    (step : ∀ U x W, P U → ¬ M.E x U → h.DAdd U x W → P W) : P A := by
  obtain ⟨F,r⟩ := h.sep (M.pow A) P p
  have z : M.E M.zero F :=
    (r _).mpr ⟨h.pow.mpr (fun _ e => (h.empty e).elim),base⟩
  refine ((r _).mp (f F z ?_)).2
  intro U x W u hx e
  obtain ⟨hu,pu⟩ := (r _).mp u
  have sub := h.pow.mp hu
  by_cases already : M.E x U
  · have eq := h.ext (x := W) (y := U) fun t =>
      (e t).trans ⟨fun a => a.elim id (fun r => r.symm ▸ already),Or.inl⟩
    exact eq.symm ▸ u
  refine (r _).mpr ⟨h.pow.mpr ?_,step U x W pu already e⟩
  intro t ht
  exact ((e _).mp ht).elim (sub t) (fun r => r.symm ▸ hx)

theorem df_nat (hn : M.E n M.N) : h.DFin n :=
  h.nat_ind h.DFin (by unfold DFin DAdd; zf_form) h.df_zero
    (fun _ _ f => h.df_add f (fun _ => h.succ)) hn

private theorem df_empty (a : ∀ z, ¬ M.E z A) : h.DFin A := by
  have eq : A = M.zero :=
    h.ext fun z => ⟨fun hz => (a z hz).elim,fun hz => (h.empty hz).elim⟩
  exact eq.symm ▸ h.df_zero

private theorem df_delete (sub : M.Sub C B) (e : h.DAdd A x B) :
    (∃ D, M.Sub D A ∧ h.DAdd D x C) ∨ M.Sub C A := by
  by_cases hx : M.E x C
  · obtain ⟨D,u⟩ := h.sep C (fun z => ¬ z = x) (by zf_form)
    refine .inl ⟨D,?_,?_⟩
    · intro z hz
      obtain ⟨c,nx⟩ := (u _).mp hz
      exact ((e _).mp (sub z c)).resolve_right nx
    · intro z
      rw [u]
      by_cases r : z = x
      · subst z
        exact ⟨fun _ => .inr rfl,fun _ => hx⟩
      · exact ⟨fun c => .inl ⟨c,r⟩,fun h => (h.resolve_right r).1⟩
  · right
    intro z hz
    exact ((e _).mp (sub _ hz)).resolve_right (fun eq => hx (eq ▸ hz))

theorem df_sub (f : h.DFin A) (s : M.Sub B A) : h.DFin B := by
  refine h.df_ind f (fun U => ∀ B, M.Sub B U → h.DFin B)
    (by unfold Sub DFin DAdd; zf_form) ?_ ?_ B s
  · exact fun _ b => h.df_empty fun z e => h.empty (b z e)
  · intro U x W ih _ e C sub
    rcases h.df_delete sub e with ⟨D,a,d⟩|c
    · exact h.df_add (ih D a) d
    · exact ih C c

include h in
private theorem df_union_mem : M.E x (M.union (M.pair A B)) ↔ M.E x A ∨ M.E x B := by
  rw [h.union]
  constructor
  · rintro ⟨y,hy,hx⟩
    rcases h.pair.mp hy with rfl | rfl
    · exact .inl hx
    · exact .inr hx
  · exact fun e => e.elim (fun a => ⟨A,h.pair.mpr (.inl rfl),a⟩)
      (fun b => ⟨B,h.pair.mpr (.inr rfl),b⟩)

theorem df_union (fa : h.DFin A) (fb : h.DFin B) : h.DFin (M.union (M.pair A B)) := by
  refine h.df_ind fb (fun U => h.DFin (M.union (M.pair A U)))
    (by unfold DFin DAdd; zf_form) ?_ ?_
  · have eq : M.union (M.pair A M.zero) = A :=
      h.ext fun _ => h.df_union_mem.trans ⟨fun e => e.resolve_right h.empty,Or.inl⟩
    exact eq.symm ▸ fa
  · intro U x W ih _ add
    apply h.df_add ih (x := x)
    intro z
    rw [h.df_union_mem,h.df_union_mem,add z,or_assoc]

/-- Subfamilies of the image of an internal family under adjoining x. -/
private theorem df_adjoin_image (f : h.DFin A) (x : V)
    (s : ∀ y, M.E y B → ∃ a, M.E a A ∧ h.DAdd a x y) : h.DFin B := by
  let p := fun U => ∀ B, (∀ y, M.E y B → ∃ a, M.E a U ∧ h.DAdd a x y) → h.DFin B
  refine h.df_ind f p (by unfold p DFin DAdd; zf_form) ?_ ?_ B s
  · intro B r
    apply h.df_empty
    intro y e
    obtain ⟨_,a,_⟩ := r y e
    exact h.empty a
  intro U v W ih _ add B r
  obtain ⟨C,c⟩ := h.sep B (fun y => ∃ a, M.E a U ∧ h.DAdd a x y)
    (by unfold DAdd; zf_form)
  have fc := ih C (fun _ e => ((c _).mp e).2)
  by_cases full : M.Sub B C
  · exact h.df_sub fc full
  have ex : ∃ y, M.E y B ∧ ¬ M.E y C := by
    apply Classical.byContradiction
    exact fun no => full (fun y e => Classical.byContradiction (fun nc => no ⟨y,e,nc⟩))
  obtain ⟨y,b,nc⟩ := ex
  have last {z} (e : M.E z B) (ne : ¬ M.E z C) : h.DAdd v x z := by
    obtain ⟨a,aw,t⟩ := r z e
    obtain rfl := ((add _).mp aw).resolve_left (fun u => ne ((c _).mpr ⟨e,a,u,t⟩))
    exact t
  apply h.df_add fc (x := y)
  intro z
  constructor
  · intro e
    by_cases m : M.E z C
    · exact .inl m
    exact .inr (h.ext fun k => (last e m k).trans (last b nc k).symm)
  · exact fun m => m.elim (fun t => ((c _).mp t).1) (fun eq => eq.symm ▸ b)

theorem df_pow (f : h.DFin A) : h.DFin (M.pow A) := by
  refine h.df_ind f (fun U => h.DFin (M.pow U)) (by unfold DFin DAdd; zf_form) ?_ ?_
  · apply h.df_add h.df_zero (x := M.zero)
    intro z
    constructor
    · intro e
      exact .inr (h.ext fun t => ⟨h.pow.mp e t,fun m => (h.empty m).elim⟩)
    · intro e
      obtain rfl := e.resolve_left h.empty
      exact h.pow.mpr fun _ t => t
  · intro U x W ih _ add
    obtain ⟨B,b⟩ := h.sep (M.pow W) (fun y => ¬ M.E y (M.pow U)) (by zf_form)
    have fb : h.DFin B := by
      apply h.df_adjoin_image ih x
      intro y hy
      obtain ⟨hw,hu⟩ := (b _).mp hy
      rcases h.df_delete (h.pow.mp hw) add with ⟨D,sub,e⟩|bad
      · exact ⟨D,h.pow.mpr sub,e⟩
      · exact (hu (h.pow.mpr bad)).elim
    apply h.df_sub (h.df_union ih fb)
    intro z hz
    apply h.df_union_mem.mpr
    by_cases u : M.E z (M.pow U)
    · exact .inl u
    · exact .inr ((b _).mpr ⟨hz,u⟩)

theorem df_prod (fa : h.DFin A) (fb : h.DFin B) : h.DFin (h.prod A B) := by
  apply h.df_sub (h.df_pow (h.df_pow (h.df_union fa fb)))
  intro z hz
  obtain ⟨a,b,ha,hb,rfl⟩ := h.prod_iff.mp hz
  have xa : M.E a (M.union (M.pair A B)) := h.df_union_mem.mpr (.inl ha)
  have xb : M.E b (M.union (M.pair A B)) := h.df_union_mem.mpr (.inr hb)
  apply h.pow.mpr
  intro s hs
  apply h.pow.mpr
  intro t ht
  rcases h.pair.mp hs with rfl | rfl
  · rcases h.pair.mp ht with rfl | rfl <;> exact xa
  · rcases h.pair.mp ht with rfl | rfl
    · exact xa
    · exact xb

theorem df_space (f : h.DFin A) : h.DFin (h.space A M.two) := by
  have b : h.DFin M.two := h.df_nat (h.ind.2 _ (h.ind.2 _ h.ind.1))
  apply h.df_sub (h.df_pow (h.df_prod f b))
  exact fun _ e => h.pow.mpr (fun _ t => h.prod_iff.mpr ((h.space_iff.mp e).1 _ t))

theorem df_cells (hn : M.E n M.N) (c : M.Cells I n K) : h.DFin K := by
  apply h.df_sub (h.df_prod (h.df_nat hn) (h.df_nat hn))
  intro z hz
  obtain ⟨a,b,_,ha,hb,rfl⟩ := (c _).mp hz
  exact h.op_mem.mpr ⟨ha,hb⟩

include h in
/-- If an injection has no unused value its inverse is a set by separation. -/
private theorem df_flip_or_miss (f : M.Injects g Y X) :
    (∃ f, M.Injects f X Y) ∨ ∃ g y, M.Injects g Y X ∧ M.E y X ∧ ∀ i, ¬ M.App g i y := by
  by_cases miss : ∃ y, M.E y X ∧ ∀ i, ¬ M.App g i y
  · obtain ⟨y,hy,m⟩ := miss
    exact .inr ⟨g,y,f,hy,m⟩
  left
  have tot (x) (hx : M.E x X) :
      ∃ y, M.E y Y ∧ M.App g y x ∧ ∀ z, M.E z Y → M.App g z x → z = y := by
    have ex : ∃ y, M.App g y x :=
      Classical.byContradiction (fun ne => miss ⟨x,hx,fun i a => ne ⟨i,a⟩⟩)
    obtain ⟨y,a⟩ := ex
    exact ⟨y,(h.app_mem f.1 a).1,a,fun _ _ b => f.2 _ _ _ b a⟩
  obtain ⟨r,fr,er⟩ := h.function X Y (fun x y => M.App g y x) (by zf_form) tot
  exact ⟨r,fr,fun _ _ _ a b => h.app_unique f.1 ((er _ _).mp a).2.2 ((er _ _).mp b).2.2⟩

private theorem df_extend_inj (e : h.DAdd A x B) (nx : ¬ M.E x A)
    (f : M.Injects g A X) (hy : M.E y X) (miss : ∀ i, ¬ M.App g i y) :
    ∃ r, M.Injects r B X := by
  let p := fun i j => M.App g i j ∨ (i = x ∧ j = y)
  have tot (i) (hi : M.E i B) :
      ∃ j, M.E j X ∧ p i j ∧ ∀ k, M.E k X → p i k → k = j := by
    rcases (e _).mp hi with a|rfl
    · obtain ⟨j,hj,gj,u⟩ := f.1.2 _ a
      exact ⟨j,hj,.inl gj,fun _ _ t => u _ (t.resolve_right (fun s => nx (s.1 ▸ a)))⟩
    · exact ⟨y,hy,.inr ⟨rfl,rfl⟩,fun _ _ t =>
        (t.resolve_left (fun s => nx (h.app_mem f.1 s).1)).2⟩
  obtain ⟨r,fr,er⟩ := h.function B X p (by unfold p; zf_form) tot
  refine ⟨r,fr,?_⟩
  intro i j k a b
  rcases ((er _ _).mp a).2.2 with u|⟨rfl,rfl⟩
  · rcases ((er _ _).mp b).2.2 with v|⟨_,rfl⟩
    · exact f.2 _ _ _ u v
    · exact (miss _ u).elim
  · exact ((((er _ _).mp b).2.2.resolve_left (miss _)).1).symm

private theorem df_compare (fy : h.DFin Y) (X : V) :
    (∃ f, M.Injects f X Y) ∨ ∃ g y, M.Injects g Y X ∧ M.E y X ∧ ∀ i, ¬ M.App g i y := by
  let p := fun U => (∃ f, M.Injects f X U) ∨
    ∃ g y, M.Injects g U X ∧ M.E y X ∧ ∀ i, ¬ M.App g i y
  refine h.df_ind fy p (by unfold p Injects IsFun; zf_form) ?_ ?_
  · exact h.df_flip_or_miss (g := M.zero)
      ⟨⟨fun _ a => (h.empty a).elim,fun _ a => (h.empty a).elim⟩,
        fun _ _ _ a => (h.empty a).elim⟩
  · intro U x W ih nx e
    rcases ih with ⟨f,⟨⟨ty,tot⟩,inj⟩⟩|⟨g,y,fg,hy,miss⟩
    · refine .inl ⟨f,⟨?_,?_⟩,inj⟩
      · intro z hz
        obtain ⟨i,j,hi,hj,rfl⟩ := ty _ hz
        exact ⟨i,j,hi,(e _).mpr (.inl hj),rfl⟩
      · intro i hi
        obtain ⟨j,hj,a,u⟩ := tot _ hi
        exact ⟨j,(e _).mpr (.inl hj),a,u⟩
    · obtain ⟨r,fr⟩ := h.df_extend_inj e nx fg hy miss
      exact h.df_flip_or_miss fr

/-- Delete one point x from a self-injection, redirecting the arrow into x
to the former value at x. This defines the smaller graph inside the model. -/
theorem df_surjective (fa : h.DFin A) (fg : M.Injects g A A) (hy : M.E y A) :
    ∃ i, M.App g i y := by
  let p := fun U => ∀ g, M.Injects g U U → ∀ y, M.E y U → ∃ i, M.App g i y
  refine h.df_ind fa p (by unfold p Injects IsFun; zf_form)
    (fun _ _ _ e => (h.empty e).elim) ?_ g fg y hy
  intro U x W ih nx add f hf y hy
  obtain ⟨v,hv,xv,_⟩ := hf.1.2 _ ((add _).mpr (.inr rfl))
  let q := fun i j => (j = v ∧ M.App f i x) ∨ (¬ j = v ∧ M.App f i j)
  have tot (i) (hi : M.E i U) :
      ∃ j, M.E j U ∧ q i j ∧ ∀ k, M.E k U → q i k → k = j := by
    obtain ⟨j,hj,a,u⟩ := hf.1.2 _ ((add _).mpr (.inl hi))
    have diff : ¬ j = v := fun e => nx (hf.2 _ _ _ (e ▸ a) xv ▸ hi)
    rcases (add _).mp hj with ju|rfl
    · refine ⟨j,ju,.inr ⟨diff,a⟩,?_⟩
      rintro k _ (⟨_,b⟩|⟨_,b⟩)
      · exact (nx ((u _ b).symm ▸ ju)).elim
      · exact u _ b
    · refine ⟨v,((add _).mp hv).resolve_right (Ne.symm diff),.inl ⟨rfl,a⟩,?_⟩
      rintro k hk (⟨e,_⟩|⟨_,b⟩)
      · exact e
      · exact (nx (u _ b ▸ hk)).elim
  obtain ⟨r,fr,er⟩ := h.function U U q (by unfold q; zf_form) tot
  have inj : M.Injects r U U := by
    refine ⟨fr,?_⟩
    intro i j k a b
    have s := ((er _ _).mp a).2.2
    have t := ((er _ _).mp b).2.2
    by_cases e : k = v
    · exact hf.2 _ _ _ (s.resolve_right (fun z => z.1 e)).2 (t.resolve_right (fun z => z.1 e)).2
    · exact hf.2 _ _ _ (s.resolve_left (fun z => e z.1)).2 (t.resolve_left (fun z => e z.1)).2
  by_cases e : y = v
  · exact ⟨x,e.symm ▸ xv⟩
  rcases (add _).mp hy with yu|rfl
  · obtain ⟨i,a⟩ := ih r inj y yu
    exact ⟨i,(((er _ _).mp a).2.2.resolve_left (fun z => e z.1)).2⟩
  · obtain ⟨i,a⟩ := ih r inj v (((add _).mp hv).resolve_right (Ne.symm e))
    exact ⟨i,(((er _ _).mp a).2.2.resolve_right (fun z => z.1 rfl)).2⟩

/-- Internal product cancellation. If X does not inject into Y then an
injection of Y into X omits x. Composing its product with the identity on T
with the given graph would give a self-injection of Y × T missing g(x,t). -/
theorem dyadic_cancel (fy : h.DFin Y) (ft : h.DFin T) (ne : ∃ t, M.E t T)
    (inj : M.Injects g (h.prod X T) (h.prod Y T)) : ∃ f, M.Injects f X Y := by
  rcases h.df_compare fy X with done|⟨r,x,fr,hx,miss⟩
  · exact done
  let p := fun i j => ∃ y a t, i = M.op y t ∧ M.App r y a ∧ M.App g (M.op a t) j
  have tot (i) (hi : M.E i (h.prod Y T)) :
      ∃ j, M.E j (h.prod Y T) ∧ p i j ∧ ∀ k, M.E k (h.prod Y T) → p i k → k = j := by
    obtain ⟨y,t,hy,ht,rfl⟩ := h.prod_iff.mp hi
    obtain ⟨a,ha,ra,ua⟩ := fr.1.2 _ hy
    obtain ⟨j,hj,gj,uj⟩ := inj.1.2 _ (h.op_mem.mpr ⟨ha,ht⟩)
    refine ⟨j,hj,⟨y,a,t,rfl,ra,gj⟩,?_⟩
    rintro k _ ⟨y',a',t',e,ra',gk⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    exact uj _ (ua _ ra' ▸ gk)
  obtain ⟨f,ff,ef⟩ := h.function _ _ p (by unfold p; zf_form) tot
  have ff' : M.Injects f (h.prod Y T) (h.prod Y T) := by
    refine ⟨ff,?_⟩
    intro i j k u v
    obtain ⟨y,a,t,rfl,ra,gk⟩ := ((ef _ _).mp u).2.2
    obtain ⟨z,b,s,rfl,rb,gk'⟩ := ((ef _ _).mp v).2.2
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp (inj.2 _ _ _ gk gk')
    exact h.op_inj.mpr ⟨fr.2 _ _ _ ra rb,rfl⟩
  obtain ⟨t,ht⟩ := ne
  obtain ⟨j,hj,gj,_⟩ := inj.1.2 _ (h.op_mem.mpr ⟨hx,ht⟩)
  obtain ⟨i,ij⟩ := h.df_surjective (h.df_prod fy ft) ff' hj
  obtain ⟨y,a,s,_,ra,ga⟩ := ((ef _ _).mp ij).2.2
  exact (miss y ((h.op_inj.mp (inj.2 _ _ _ ga gj)).1 ▸ ra)).elim

end IU872.ZF.Ops.Model
