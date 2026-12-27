import IU13BGmAnalytic

/-! The internal continuous reductions into the square are equivalently
given by two ordinary internal continuous Cantor maps. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {S H U V i n m x e u v x' e' u' v' : M.obj}
variable {P t A W f g j B C : M.obj}

theorem rectangle (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (p : ∀ W, M.mem W t ↔ CantorOpen M W) (b : M.mem B t) (c : M.mem C t) :
    ∃ U, OpenSquare M P t U ∧ ∀ a d, M.atPair U a d ↔ M.mem a B ∧ M.mem d C := by
  obtain ⟨U,r⟩ := M.cartesian B C
  have h (a d) : M.atPair U a d ↔ M.mem a B ∧ M.mem d C := by
    constructor
    · intro l
      obtain ⟨_,_,u,v,q⟩ := (r _).mp l
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) q
      exact ⟨u,v⟩
    · exact fun l => (r _).mpr ⟨a,d,l.1,l.2,rfl⟩
  refine ⟨U,⟨?_,?_⟩,h⟩
  · intro x hx
    obtain ⟨a,d,u,v,rfl⟩ := (r _).mp hx
    exact (z _).mpr ⟨a,d,((p _).mp b).1 _ u,((p _).mp c).1 _ v,rfl⟩
  · intro a d l
    obtain ⟨u,v⟩ := (h a d).mp l
    exact ⟨B,C,b,c,u,v,fun _ _ e f => (h _ _).mpr ⟨e,f⟩⟩

theorem coordinates (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (p : ∀ W, M.mem W t ↔ CantorOpen M W) (h : intoSquare M P t j) :
    ∃ f g, Continuous M (M.power M.omega) t f ∧ Continuous M (M.power M.omega) t g ∧
      ∀ x, real M x → M.app j x = M.ordered (M.app f x) (M.app g x) := by
  let X := M.power M.omega
  obtain ⟨R,r⟩ := M.relate X X (M.env j) (fun s =>
    ∃ z b, M.atPair (s 2) (s 0) z ∧ z = M.ordered (s 1) b) (by int16410)
  obtain ⟨T,q⟩ := M.relate X X (M.env j) (fun s =>
    ∃ z a, M.atPair (s 2) (s 0) z ∧ z = M.ordered a (s 1)) (by int16410)
  obtain ⟨f,m,a⟩ := select r (fun x hx => by
    obtain ⟨u,v,hu,_,e⟩ := (z _).mp (h.1.2 _ hx).1
    exact ⟨u,hu,_,v,(h.1.2 _ hx).2,e⟩)
  obtain ⟨g,n,b⟩ := select q (fun x hx => by
    obtain ⟨u,v,_,hv,e⟩ := (z _).mp (h.1.2 _ hx).1
    exact ⟨v,hv,_,u,(h.1.2 _ hx).2,e⟩)
  have pair (x) (hx : real M x) : M.app j x = M.ordered (M.app f x) (M.app g x) := by
    obtain ⟨_,_,l,rfl⟩ := a x hx
    obtain ⟨_,_,k,rfl⟩ := b x hx
    have d := map_at h.1 l
    have v := map_at h.1 k
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (d.symm.trans v)
    exact d
  have o : M.mem X t := (p _).mpr ⟨fun _ e => e,
    fun _ _ => ⟨_,M.laws.infinity.1.1,fun _ e _ => e⟩⟩
  refine ⟨f,g,⟨m,?_⟩,⟨n,?_⟩,pair⟩
  · intro B u
    obtain ⟨D,d,v⟩ := rectangle z p u o
    obtain ⟨U,t',e⟩ := h.2 _ d
    refine ⟨U,t',fun x => (e x).trans (and_congr_right fun hx => ?_)⟩
    rw [pair x hx]
    exact (v _ _).trans ⟨And.left,fun s => ⟨s,(n.2 _ hx).1⟩⟩
  · intro B u
    obtain ⟨D,d,v⟩ := rectangle z p o u
    obtain ⟨U,t',e⟩ := h.2 _ d
    refine ⟨U,t',fun x => (e x).trans (and_congr_right fun hx => ?_)⟩
    rw [pair x hx]
    exact (v _ _).trans ⟨And.right,fun s => ⟨(m.2 _ hx).1,s⟩⟩

theorem pair_continuous (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (p : ∀ W, M.mem W t ↔ CantorOpen M W)
    (hf : Continuous M (M.power M.omega) t f) (hg : Continuous M (M.power M.omega) t g) :
    ∃ j, intoSquare M P t j ∧ ∀ x, real M x → M.app j x = M.ordered (M.app f x) (M.app g x) := by
  obtain ⟨R,r⟩ := M.relate (M.power M.omega) P (push f (M.env g))
    (fun s => ∃ a b, M.atPair (s 2) (s 0) a ∧ M.atPair (s 3) (s 0) b ∧
      s 1 = M.ordered a b) (by int16410)
  obtain ⟨j,m,k⟩ := select r (fun x hx =>
    ⟨_,(z _).mpr ⟨_,_,(hf.1.2 _ hx).1,(hg.1.2 _ hx).1,rfl⟩,_,_,
      (hf.1.2 _ hx).2,(hg.1.2 _ hx).2,rfl⟩)
  have pair (x) (hx : real M x) : M.app j x = M.ordered (M.app f x) (M.app g x) := by
    obtain ⟨a,b,l,h,e⟩ := k x hx
    change M.atPair f x a at l
    change M.atPair g x b at h
    rw [map_at hf.1 l,map_at hg.1 h]
    exact e
  refine ⟨j,⟨m,?_⟩,pair⟩
  intro U u
  obtain ⟨T,d⟩ := pre_set m U
  refine ⟨T,(p _).mpr ⟨fun _ h => ((d _).mp h).1,?_⟩,d⟩
  intro x hx
  obtain ⟨l,y⟩ := (d _).mp hx
  rw [pair x l] at y
  obtain ⟨B,C,b,c,r,s,e⟩ := u.2 _ _ y
  obtain ⟨D,o,v⟩ := hf.2 _ b
  obtain ⟨E,a,w⟩ := hg.2 _ c
  obtain ⟨i,hi,α⟩ := ((p _).mp o).2 _ ((v _).mpr ⟨l,r⟩)
  obtain ⟨k,hk,β⟩ := ((p _).mp a).2 _ ((w _).mpr ⟨l,s⟩)
  obtain ⟨n,hn,t₁,t₂⟩ := two_lengths hi hk
  refine ⟨n,hn,?_⟩
  intro x' h q
  refine (d _).mpr ⟨h,?_⟩
  rw [pair _ h]
  exact e _ _ ((v _).mp (α _ h (fun _ j => q _ (t₁ _ j)))).2
    ((w _).mp (β _ h (fun _ j => q _ (t₂ _ j)))).2

theorem reduction_iff (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (p : ∀ W, M.mem W t ↔ CantorOpen M W) :
    toSquare M P t W A ↔ ∃ f g, Continuous M (M.power M.omega) t f ∧
      Continuous M (M.power M.omega) t g ∧
      ∀ x, real M x → (M.mem x W ↔ M.atPair A (M.app f x) (M.app g x)) := by
  constructor
  · rintro ⟨j,h,e⟩
    obtain ⟨f,g,r,s,v⟩ := coordinates z p h
    exact ⟨f,g,r,s,fun x hx => e _ _ _ hx (v _ hx)⟩
  · rintro ⟨f,g,r,s,e⟩
    obtain ⟨j,h,v⟩ := pair_continuous z p r s
    refine ⟨j,h,?_⟩
    intro x a b hx l
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((v _ hx).symm.trans l)
    exact e _ hx

end IU13B.ModelBT.Wadge
