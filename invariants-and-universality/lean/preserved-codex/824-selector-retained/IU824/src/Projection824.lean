import Path824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
open IU16410
namespace Brief824
universe u v
variable {N : Sets.{u}} {M : Sets.{v}}
namespace ZF
open Syntax
theorem compose (h : ZF M) {a b X Y Z : M.obj} (ma : M.Map a X Y) (mb : M.Map b Y Z) :
    ∃ c, M.Map c X Z ∧ ∀ x, M.mem x X → M.app c x = M.app b (M.app a x) := by
  let q := someQ (someQ (both (cell 4 3 1) (both (cell 5 1 0) (ord 2 3 0))))
  let s := push a fun _ => b
  have rigid : ∀ x, M.mem x X → ∀ t, q.holds M.mem (push t (push x s)) ↔
      t = M.ordered x (M.app b (M.app a x)) := by
    intro x hx t
    simp only [q,s,some_ok,both_ok,cell_ok _ h,ord_ok _ h,push]
    constructor
    · rintro ⟨y,z,xy,yz,rfl⟩
      rw [(h.fmap ma xy).2,(h.fmap mb yz).2]
    · rintro rfl
      exact ⟨_,_,(ma.2 x hx).2,(mb.2 _ (ma.2 x hx).1).2,rfl⟩
  obtain ⟨c,hc⟩ := h.replacement q s X (fun x hx =>
    ⟨_,(rigid x hx _).mpr rfl,fun t => (rigid x hx t).mp⟩)
  have top : ∀ x, M.mem x X → M.atPair c x (M.app b (M.app a x)) :=
    fun x hx => (hc _).mpr ⟨x,hx,(rigid x hx _).mpr rfl⟩
  have eq : ∀ x, M.mem x X → M.app c x = M.app b (M.app a x) := by
    intro x hx
    apply h.application _ _ _ (top _ hx)
    intro z hz
    obtain ⟨u,hu,ht⟩ := (hc _).mp hz
    obtain ⟨rfl,e⟩ := h.ordered_inj ((rigid _ hu _).mp ht)
    exact e
  refine ⟨c,⟨?_,?_⟩,eq⟩
  · intro t ht
    obtain ⟨x,hx,hq⟩ := (hc _).mp ht
    exact ⟨x,hx,by rw [eq x hx]; exact (rigid _ hx _).mp hq⟩
  · intro x hx
    rw [eq x hx]
    exact ⟨(mb.2 _ (ma.2 _ hx).1).1,top x hx⟩
end ZF

namespace Path
/-- The countable tree is presented by a set of numbered nodes X and edge
relation E. The two node labels read a binary digit and a witness integer.
All three sequences in the projection must belong to the model. -/
def projects (M : Sets.{u}) (X E f g x : M.obj) :=
  real M x ∧ ∃ y p, regVec M y ∧ M.Map p M.omega X ∧
    ∀ k, nat M k →
      M.atPair E (M.app p k) (M.app p (M.succ k)) ∧
      M.app x k = M.app f (M.app p k) ∧ M.app y k = M.app g (M.app p k)

theorem projected_iff_path (h : ZF M) {X E f g : M.obj}
    (hf : M.Map f X M.two) (hg : M.Map g X M.omega) :
    (∃ x, projects M X E f g x) ↔ branch M X E := by
  constructor
  · rintro ⟨x,_,y,p,_,hp,s⟩
    exact ⟨p,hp,fun _ hk => (s _ hk).1⟩
  · rintro ⟨p,hp,s⟩
    obtain ⟨x,hx,rx⟩ := h.compose hp hf
    obtain ⟨y,hy,ry⟩ := h.compose hp hg
    exact ⟨x,hx,y,p,hy,hp,fun _ hk => ⟨s _ hk,rx _ hk,ry _ hk⟩⟩

theorem empty_iff_rank (h : ZF M) {X E f g : M.obj}
    (sub : M.sub X M.omega) (hf : M.Map f X M.two) (hg : M.Map g X M.omega) :
    (¬ ∃ x, projects M X E f g x) ↔ ∃ G, Rank.ranking M X E G := by
  rw [projected_iff_path h hf hg,pathless_iff_rank h sub]

/-- Both directions of projection emptiness for an unchanged internal tree,
by a constructed inner rank. The external universe may be ill-founded. -/
theorem projection_absolute (j : Inner N M) {X E f g : N.obj} (sub : N.sub X N.omega)
    (hf : N.Map f X N.two) (hg : N.Map g X N.omega) :
    (¬ ∃ x, projects M (j.i X) (j.i E) (j.i f) (j.i g) x) ↔
    ¬ ∃ x, projects N X E f g x := by
  have hf' := (j.map_iff ..).mpr hf
  have hg' := (j.map_iff ..).mpr hg
  rw [j.two] at hf'
  rw [j.omega] at hg'
  rw [projected_iff_path j.outside hf' hg',projected_iff_path j.inside hf hg,
    pathless_absolute j sub]

theorem rank_survives (j : Inner N M) {X E f g : N.obj} (sub : N.sub X N.omega)
    (hf : N.Map f X N.two) (hg : N.Map g X N.omega)
    (empty : ¬ ∃ x, projects N X E f g x) :
    ∃ G, Rank.ranking N X E G ∧ Rank.ranking M (j.i X) (j.i E) (j.i G) ∧
      ¬ ∃ x, projects M (j.i X) (j.i E) (j.i f) (j.i g) x := by
  obtain ⟨G,hG⟩ := (empty_iff_rank j.inside sub hf hg).mp empty
  exact ⟨G,hG,j.ranking hG,(projection_absolute j sub hf hg).mpr empty⟩
end Path
end Brief824
