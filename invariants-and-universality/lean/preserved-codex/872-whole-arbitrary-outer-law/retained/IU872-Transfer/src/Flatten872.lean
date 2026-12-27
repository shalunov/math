import History872

/-!
Transport ordinary natural-play determinacy to paired rounds.
Doubling, interlacing, splitting and changing the payoff are all internal
to the structure. The histories and strategies on rounds are unchanged.
-/

namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)

def Steps (D : V) : Prop :=
  M.App D M.zero M.zero ∧ ∀ i j, M.E i M.N → M.E j M.N →
    M.App D i j → M.App D (M.succ i) (M.succ (M.succ j))

/-- The least relation containing (0,0) closed under (i,j) ↦ (i+1,j+2). -/
def Twice (i j : V) : Prop :=
  M.E i M.N ∧ M.E j M.N ∧ ∀ D, M.Steps D → M.App D i j

def Flattens (x y z : V) : Prop :=
  ∀ i j, M.Twice i j → (∀ v, M.App x i v ↔ M.App z j v) ∧
    (∀ v, M.App y i v ↔ M.App z (M.succ j) v)

variable {M}
theorem FO.twice {X : Type u} [Context V X] {i j : X → V} (hi : M.Term i) (hj : M.Term j) :
    M.FO (fun x => M.Twice (i x) (j x)) := by
  unfold Twice
  apply FO.and
  · exact .mem hi .c
  apply FO.and
  · exact .mem hj .c
  apply FO.all
  apply FO.imp
  · unfold Steps
    apply FO.and
    · exact FO.app .last .c .c
    apply FO.all
    apply FO.all
    apply FO.imp
    · exact .mem (.prev .last) .c
    apply FO.imp
    · exact .mem .last .c
    apply FO.imp
    · exact FO.app (.prev (.prev .last)) (.prev .last) .last
    exact FO.app (.prev (.prev .last)) (.succ (.prev .last)) (.succ (.succ .last))
  · exact FO.app .last (.prev hi) (.prev hj)

theorem FO.flattens {X : Type u} [Context V X] {x y z : X → V} (hx : M.Term x) (hy : M.Term y)
    (hz : M.Term z) : M.FO (fun t => M.Flattens (x t) (y t) (z t)) := by
  unfold Flattens
  apply FO.all
  apply FO.all
  apply FO.imp
  · exact FO.twice (.prev .last) .last
  apply FO.and
  · apply FO.all
    apply FO.iff
    · exact FO.app (.prev (.prev (.prev hx))) (.prev (.prev .last)) .last
    · exact FO.app (.prev (.prev (.prev hz))) (.prev .last) .last
  · apply FO.all
    apply FO.iff
    · exact FO.app (.prev (.prev (.prev hy))) (.prev (.prev .last)) .last
    · exact FO.app (.prev (.prev (.prev hz))) (.succ (.prev .last)) .last

namespace Model
variable (h : M.Model)

/-- Ordinary alternating-move AD with one natural stream as payoff code,
and the finite histories written as in the paired-round presentation. -/
def FlatAD : Prop :=
  let R := h.space M.N M.N
  ∀ W, M.Sub W R →
    (∃ S, M.Strat false S ∧ ∀ x, M.E x R → ∀ y, M.E y R → ∀ z, M.E z R →
      M.Flattens x y z → M.Follows false S y x → M.E z W) ∨
    (∃ S, M.Strat true S ∧ ∀ x, M.E x R → ∀ y, M.E y R → ∀ z, M.E z R →
      M.Flattens x y z → M.Follows true S x y → ¬ M.E z W)

variable {i j k l n x y z x' y' z' : V}
include h

theorem succ_ne_zero {i : V} : M.succ i ≠ M.zero := by
  intro he
  have hi : M.E i (M.succ i) := h.succ.mpr (.inr rfl)
  rw [he] at hi
  exact h.empty hi

theorem succ_cancel (he : M.succ i = M.succ j) : i = j := by
  have hi : M.E i (M.succ j) := he ▸ h.succ.mpr (.inr rfl)
  have hj : M.E j (M.succ i) := he.symm ▸ h.succ.mpr (.inr rfl)
  rcases h.succ.mp hi with hij|e
  · rcases h.succ.mp hj with hji|e
    · have a : M.E i (M.pair i j) := h.pair.mpr (.inl rfl)
      have b : M.E j (M.pair i j) := h.pair.mpr (.inr rfl)
      obtain ⟨m,hm,hd⟩ := h.foundation ⟨_,a⟩
      rcases h.pair.mp hm with rfl|rfl
      · exact (hd _ hji b).elim
      · exact (hd _ hij a).elim
    · exact e.symm
  · exact e

theorem twice_zero : M.Twice M.zero M.zero :=
  ⟨h.ind.1,h.ind.1,fun _ hs => hs.1⟩

theorem twice_step (a : M.Twice i j) : M.Twice (M.succ i) (M.succ (M.succ j)) :=
  ⟨h.ind.2 _ a.1,h.ind.2 _ (h.ind.2 _ a.2.1),fun D hs => hs.2 _ _ a.1 a.2.1 (a.2.2 D hs)⟩

theorem twice_prev (a : M.Twice i j) :
    (i = M.zero ∧ j = M.zero) ∨ ∃ k l, M.Twice k l ∧ i = M.succ k ∧ j = M.succ (M.succ l) := by
  let P := fun i j => (i = M.zero ∧ j = M.zero) ∨
    ∃ k l, M.Twice k l ∧ i = M.succ k ∧ j = M.succ (M.succ l)
  have dec : M.FO (fun t : V × V => P t.1 t.2) := by
    unfold P
    apply FO.or
    · zf_form
    apply FO.ex
    apply FO.ex
    apply FO.and
    · exact FO.twice (.prev .last) .last
    · zf_form
  obtain ⟨D,_,d⟩ := h.graph M.N M.N P dec
  have stepD : M.Steps D := by
    refine ⟨(d _ _).mpr ⟨h.ind.1,h.ind.1,.inl ⟨rfl,rfl⟩⟩,?_⟩
    intro k l hk hl hd
    refine (d _ _).mpr ⟨h.ind.2 _ hk,h.ind.2 _ (h.ind.2 _ hl),.inr ⟨k,l,?_,rfl,rfl⟩⟩
    rcases ((d _ _).mp hd).2.2 with ⟨rfl,rfl⟩|⟨u,v,hu,rfl,rfl⟩
    · exact h.twice_zero
    · exact h.twice_step hu
  exact ((d _ _).mp (a.2.2 D stepD)).2.2

theorem twice_any (hi : M.E i M.N) : ∃ j, M.Twice i j := by
  refine h.nat_ind (fun i => ∃ j, M.Twice i j) ?_ ⟨_,h.twice_zero⟩ ?_ hi
  · apply FO.ex
    exact FO.twice (.prev .root) .last
  · rintro i _ ⟨_,a⟩
    exact ⟨_,h.twice_step a⟩

theorem twice_cover (hj : M.E j M.N) :
    (∃ i, M.Twice i j) ∨ (∃ i k, M.Twice i k ∧ j = M.succ k) := by
  refine h.nat_ind (fun j => (∃ i, M.Twice i j) ∨ (∃ i k, M.Twice i k ∧ j = M.succ k))
    ?_ (.inl ⟨_,h.twice_zero⟩) ?_ hj
  · apply FO.or
    · apply FO.ex
      exact FO.twice .last (.prev .root)
    · apply FO.ex
      apply FO.ex
      apply FO.and
      · exact FO.twice (.prev .last) .last
      · exact .eq (.prev (.prev .root)) (.succ .last)
  · rintro j _ (⟨i,a⟩|⟨i,k,a,rfl⟩)
    · exact .inr ⟨i,j,a,rfl⟩
    · exact .inl ⟨_,h.twice_step a⟩

theorem twice_props (a : M.Twice i j) :
    (∀ k, M.Twice i k → k = j) ∧ (∀ k, M.Twice k j → k = i) ∧
      ∀ k, ¬ M.Twice k (M.succ j) := by
  let P := fun i => ∀ j, M.Twice i j →
    (∀ k, M.Twice i k → k = j) ∧ (∀ k, M.Twice k j → k = i) ∧ ∀ k, ¬ M.Twice k (M.succ j)
  have fp : M.FO P := by
    unfold P
    apply FO.all
    apply FO.imp
    · exact FO.twice (.prev .root) .last
    apply FO.and
    · apply FO.all
      apply FO.imp
      · exact FO.twice (.prev (.prev .root)) .last
      · exact .eq .last (.prev .last)
    apply FO.and
    · apply FO.all
      apply FO.imp
      · exact FO.twice .last (.prev .last)
      · exact .eq .last (.prev (.prev .root))
    · apply FO.all
      apply FO.neg
      exact FO.twice .last (.succ (.prev .last))
  suffices P i from this j a
  refine h.nat_ind P fp ?_ ?_ a.1
  · intro j aj
    rcases h.twice_prev aj with ⟨_,rfl⟩|⟨_,_,_,e,_⟩
    · refine ⟨?_,?_,?_⟩
      · intro k ak
        rcases h.twice_prev ak with ⟨_,e⟩|⟨_,_,_,e,_⟩
        · exact e
        · exact (h.succ_ne_zero e.symm).elim
      · intro k ak
        rcases h.twice_prev ak with ⟨e,_⟩|⟨_,_,_,_,e⟩
        · exact e
        · exact (h.succ_ne_zero e.symm).elim
      · intro k ak
        rcases h.twice_prev ak with ⟨_,e⟩|⟨_,_,_,_,e⟩
        · exact h.succ_ne_zero e
        · exact h.succ_ne_zero (h.succ_cancel e).symm
    · exact (h.succ_ne_zero e.symm).elim
  · intro i _ ih j aj
    rcases h.twice_prev aj with ⟨e,_⟩|⟨k,l,d,e,rfl⟩
    · exact (h.succ_ne_zero e).elim
    have ek := h.succ_cancel e
    subst k
    obtain ⟨un,in',ds⟩ := ih _ d
    refine ⟨?_,?_,?_⟩
    · intro m am
      rcases h.twice_prev am with ⟨e',_⟩|⟨u,v,av,eu,rfl⟩
      · exact (h.succ_ne_zero e').elim
      have ei := h.succ_cancel eu
      subst u
      rw [un _ av]
    · intro m am
      rcases h.twice_prev am with ⟨_,e'⟩|⟨u,v,av,rfl,ev⟩
      · exact (h.succ_ne_zero e').elim
      have el := h.succ_cancel (h.succ_cancel ev)
      subst v
      rw [in' _ av]
    · intro m am
      rcases h.twice_prev am with ⟨_,e'⟩|⟨u,v,av,_,ev⟩
      · exact h.succ_ne_zero e'
      have el := h.succ_cancel (h.succ_cancel ev)
      subst v
      exact ds _ av

theorem flat_exists (hx : M.E x (h.space M.N M.N)) (hy : M.E y (h.space M.N M.N)) :
    ∃ z, M.E z (h.space M.N M.N) ∧ M.Flattens x y z := by
  let A := fun j v => (∃ i, M.Twice i j ∧ M.App x i v) ∨
    (∃ i k, M.Twice i k ∧ j = M.succ k ∧ M.App y i v)
  have dec : M.FO (fun t : V × V => A t.1 t.2) := by
    unfold A
    apply FO.or
    · apply FO.ex
      apply FO.and
      · exact FO.twice .last (.prev (.prev .root))
      · zf_form
    · apply FO.ex
      apply FO.ex
      apply FO.and
      · exact FO.twice (.prev .last) .last
      · zf_form
  have fx := h.space_iff.mp hx
  have fy := h.space_iff.mp hy
  have even {i j v} (a : M.Twice i j) : A j v ↔ M.App x i v := by
    constructor
    · rintro (⟨k,ak,hv⟩|⟨k,l,ak,rfl,_⟩)
      · exact (h.twice_props a).2.1 _ ak ▸ hv
      · exact ((h.twice_props ak).2.2 _ a).elim
    · exact fun hv => .inl ⟨_,a,hv⟩
  have odd {i j v} (a : M.Twice i j) : A (M.succ j) v ↔ M.App y i v := by
    constructor
    · rintro (⟨k,ak,_⟩|⟨k,l,ak,el,hv⟩)
      · exact ((h.twice_props a).2.2 _ ak).elim
      · have ej := h.succ_cancel el
        subst l
        exact (h.twice_props a).2.1 _ ak ▸ hv
    · exact fun hv => .inr ⟨_,_,a,rfl,hv⟩
  have tot : ∀ j, M.E j M.N → ∃ v, M.E v M.N ∧ A j v ∧ ∀ w, M.E w M.N → A j w → w = v := by
    intro j hj
    rcases h.twice_cover hj with ⟨i,a⟩|⟨i,k,a,rfl⟩
    · obtain ⟨v,hv,vx,un⟩ := fx.2 _ a.1
      exact ⟨v,hv,(even a).mpr vx,fun w _ hw => un _ ((even a).mp hw)⟩
    · obtain ⟨v,hv,vy,un⟩ := fy.2 _ a.1
      exact ⟨v,hv,(odd a).mpr vy,fun w _ hw => un _ ((odd a).mp hw)⟩
  obtain ⟨z,fz,hz⟩ := h.function M.N M.N A dec tot
  refine ⟨z,h.space_iff.mpr fz,?_⟩
  intro i j a
  constructor
  · intro v
    rw [hz]
    exact ⟨fun hv => ⟨a.2.1,(h.app_mem fx hv).2,(even a).mpr hv⟩,fun hv => (even a).mp hv.2.2⟩
  · intro v
    rw [hz]
    exact ⟨fun hv => ⟨h.ind.2 _ a.2.1,(h.app_mem fy hv).2,(odd a).mpr hv⟩,fun hv => (odd a).mp hv.2.2⟩

theorem flat_unique (hz : M.E z (h.space M.N M.N)) (hz' : M.E z' (h.space M.N M.N))
    (f : M.Flattens x y z) (g : M.Flattens x y z') : z = z' := by
  apply h.fun_ext (h.space_iff.mp hz) (h.space_iff.mp hz')
  intro t ht v tv
  rcases h.twice_cover ht with ⟨i,a⟩|⟨i,j,a,rfl⟩
  · exact ((g _ _ a).1 v).mp (((f _ _ a).1 v).mpr tv)
  · exact ((g _ _ a).2 v).mp (((f _ _ a).2 v).mpr tv)

theorem split_exists (hz : M.E z (h.space M.N M.N)) :
    ∃ x y, M.E x (h.space M.N M.N) ∧ M.E y (h.space M.N M.N) ∧ M.Flattens x y z := by
  have fz := h.space_iff.mp hz
  have half (b : Bool) :
      ∃ x, M.E x (h.space M.N M.N) ∧
        ∀ i j, M.Twice i j → ∀ v, M.App x i v ↔ M.App z (if b then M.succ j else j) v := by
    let t := fun j => if b then M.succ j else j
    let A := fun i v => ∃ j, M.Twice i j ∧ M.App z (t j) v
    have dec : M.FO (fun p : V × V => A p.1 p.2) := by
      unfold A
      apply FO.ex
      apply FO.and
      · exact FO.twice (.prev (.prev .root)) .last
      · unfold t
        cases b
        · exact FO.app .c .last (.prev .last)
        · exact FO.app .c (.succ .last) (.prev .last)
    have spec {i j v} (a : M.Twice i j) : A i v ↔ M.App z (t j) v := by
      constructor
      · rintro ⟨k,ak,hv⟩
        exact (h.twice_props a).1 _ ak ▸ hv
      · exact fun hv => ⟨j,a,hv⟩
    have tot : ∀ i, M.E i M.N → ∃ v, M.E v M.N ∧ A i v ∧ ∀ w, M.E w M.N → A i w → w = v := by
      intro i hi
      obtain ⟨j,a⟩ := h.twice_any hi
      have ht : M.E (t j) M.N := by
        cases b
        · exact a.2.1
        · exact h.ind.2 _ a.2.1
      obtain ⟨v,hv,vz,un⟩ := fz.2 _ ht
      exact ⟨v,hv,(spec a).mpr vz,fun w _ hw => un _ ((spec a).mp hw)⟩
    obtain ⟨x,fx,hx⟩ := h.function M.N M.N A dec tot
    refine ⟨x,h.space_iff.mpr fx,?_⟩
    intro i j a v
    exact ⟨fun hv => (spec a).mp ((hx _ _).mp hv).2.2,
      fun hv => (hx _ _).mpr ⟨a.1,(h.app_mem fz hv).2,(spec a).mpr hv⟩⟩
  obtain ⟨x,hx,ex⟩ := half false
  obtain ⟨y,hy,ey⟩ := half true
  exact ⟨x,y,hx,hy,fun i j a => ⟨ex i j a,ey i j a⟩⟩

theorem split_unique (hx : M.E x (h.space M.N M.N)) (hx' : M.E x' (h.space M.N M.N))
    (hy : M.E y (h.space M.N M.N)) (hy' : M.E y' (h.space M.N M.N))
    (f : M.Flattens x y z) (g : M.Flattens x' y' z) : x = x' ∧ y = y' := by
  constructor
  · apply h.fun_ext (h.space_iff.mp hx) (h.space_iff.mp hx')
    intro i hi v hv
    obtain ⟨j,a⟩ := h.twice_any hi
    exact ((g i j a).1 v).mpr (((f i j a).1 v).mp hv)
  · apply h.fun_ext (h.space_iff.mp hy) (h.space_iff.mp hy')
    intro i hi v hv
    obtain ⟨j,a⟩ := h.twice_any hi
    exact ((g i j a).2 v).mpr (((f i j a).2 v).mp hv)

/-- Each paired payoff is transported by one instance of first-order separation.
The same winning strategy works on the original paired payoff. -/
theorem of_flat (ad : h.FlatAD) : h.AD := by
  let R := h.space M.N M.N
  intro W _
  let P := fun z => ∃ x y, M.E x R ∧ M.E y R ∧ M.Flattens x y z ∧ M.App W x y
  have dec : M.FO P := by
    unfold P
    apply FO.ex
    apply FO.ex
    apply FO.and
    · exact .mem (.prev .last) .c
    apply FO.and
    · exact .mem .last .c
    apply FO.and
    · exact FO.flattens (.prev .last) .last (.prev (.prev .root))
    · exact FO.app .c (.prev .last) .last
  obtain ⟨A,hA⟩ := h.sep R P dec
  rcases ad A (fun z hz => ((hA z).mp hz).1) with ⟨S,hS,win⟩|⟨S,hS,win⟩
  · refine .inl ⟨S,hS,?_⟩
    intro x hx y hy f
    obtain ⟨z,hz,e⟩ := h.flat_exists hx hy
    obtain ⟨_,x',y',hx',hy',e',w⟩ := (hA z).mp (win _ hx _ hy _ hz e f)
    obtain ⟨rfl,rfl⟩ := h.split_unique hx hx' hy hy' e e'
    exact w
  · refine .inr ⟨S,hS,?_⟩
    intro x hx y hy f w
    obtain ⟨z,hz,e⟩ := h.flat_exists hx hy
    exact win _ hx _ hy _ hz e f ((hA z).mpr ⟨hz,x,y,hx,hy,e,w⟩)

theorem flat_iff : h.FlatAD ↔ h.AD := by
  refine ⟨h.of_flat,?_⟩
  intro ad W _
  let R := h.space M.N M.N
  let P := fun x y => ∃ z, M.E z R ∧ M.Flattens x y z ∧ M.E z W
  have dec : M.FO (fun t : V × V => P t.1 t.2) := by
    unfold P
    apply FO.ex
    apply FO.and
    · exact .mem .last .c
    apply FO.and
    · exact FO.flattens (.prev (.prev .root)) (.prev .last) .last
    · exact .mem .last .c
  obtain ⟨A,sub,hA⟩ := h.graph R R P dec
  rcases ad A sub with ⟨S,hS,win⟩|⟨S,hS,win⟩
  · refine .inl ⟨S,hS,?_⟩
    intro x hx y hy z hz e f
    obtain ⟨_,_,z',hz',e',w⟩ := (hA x y).mp (win _ hx _ hy f)
    exact h.flat_unique hz' hz e' e ▸ w
  · refine .inr ⟨S,hS,?_⟩
    intro x hx y hy z hz e f w
    exact win _ hx _ hy f ((hA x y).mpr ⟨hx,hy,z,hz,e,w⟩)

end Model
end IU872.ZF.Ops
