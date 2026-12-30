import NeemanBoundedRanks

/-! The countable-image argument of Claim 2.9, inside the issuing stage. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {X φ F B a b c A C D e f x y z : M.obj}

structure RegularCut (M : ZFCModel.{0}) (X φ F B : M.obj) : Prop where
  hist : History M X φ F
  top : M.atPair F φ B
  lim : ∀ i, M.mem i φ → M.mem (M.succ i) φ
  cf : NoOmegaCofinal M X φ

namespace RegularCut
variable (r : RegularCut M X φ F B)
include r

theorem inner : M.mem B X := edge_mem r.hist.trans r.hist.book r.top

theorem earlier (m : M.mem x B) : ∃ i, M.mem i φ ∧ ∃ Z, M.atPair F i Z ∧ M.sub x Z :=
  (r.hist.read (at_top _ _) r.top (r.hist.trans _ r.inner _ m)).mp m

theorem bound (h : Fragment M X) (d : M.mem D X) (u : M.mem e X)
    (me : M.Map e M.omega D) (onto : M.Onto e M.omega D) (v : M.mem f X)
    (mf : M.Map f D B) :
    ∃ a, M.mem a φ ∧ ∃ A, M.atPair F a A ∧ ∀ x, M.mem x D → M.mem (M.app f x) A := by
  have q := h.ordered v r.hist.book
  have exist (i) (di : M.mem i D) : ∃ y, M.mem y φ ∧ Sees M X (M.ordered f F) i y := by
    have p := mf.2 _ di
    have ix := h.trans _ d _ di
    have tx := h.trans _ r.inner _ p.1
    obtain ⟨a,ha,A,pa,s⟩ := r.earlier p.1
    have l := r.lim a ha
    obtain ⟨C,t⟩ := r.hist.exists_at (below_top l)
    have cx := edge_mem h.trans r.hist.book t
    have m := (r.hist.read (below_top l) t tx).mpr ⟨a,at_top _ _,A,pa,s⟩
    exact ⟨_,l,_,v,_,r.hist.book,(ordered_in_iff h.trans q v r.hist.book).mpr rfl,
      _,tx,(graphIn_iff h.trans v ix tx).mpr p.2,_,cx,
      (graphIn_iff h.trans r.hist.book (h.trans _ r.hist.height _ l) cx).mpr t,m⟩
  obtain ⟨g,gx,m,ev⟩ := h.choice _ (sees_test M) _ d _ r.hist.height _ q exist
  obtain ⟨b,hb,gt⟩ := small_range h r.hist.ord r.hist.height r.cf d u me onto gx m
  obtain ⟨C,t⟩ := r.hist.exists_at (below_top hb)
  refine ⟨_,hb,_,t,fun i di => ?_⟩
  obtain ⟨_,u',_,v',eq,x,xx,p,U,ux,l,w⟩ := ev _ di
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans q u' v').mp eq)
  have p' := (graphIn_iff h.trans v (h.trans _ d _ di) xx).mp p
  have yx := h.trans _ r.hist.height _ (m.2 _ di).1
  have l' := (graphIn_iff h.trans r.hist.book yx ux).mp l
  rw [map_at mf p']
  exact (r.hist.below (below_top hb) t (gt _ di) l').2 _ w

theorem pair_next (h : Fragment M X) (aφ : M.mem a φ) (ha : M.atPair F a A)
    (hb : M.atPair F (M.succ a) C) (xA : M.mem x A) (yA : M.mem y A) :
    M.mem (M.pair x y) C := by
  have s := h.trans _ (edge_mem h.trans r.hist.book ha)
  refine (r.hist.read (below_top (r.lim _ aφ)) hb (h.pair (s _ xA) (s _ yA))).mpr
    ⟨_,at_top _ _,_,ha,fun z hz => ?_⟩
  exact ((M.laws.pair_spec _ _ _).mp hz).elim (fun q => q.symm ▸ xA) (fun q => q.symm ▸ yA)

theorem graph (h : Fragment M X) (db : M.mem D B) (u : M.mem e X)
    (me : M.Map e M.omega D) (onto : M.Onto e M.omega D) (v : M.mem f X)
    (mf : M.Map f D B) : M.mem f B := by
  obtain ⟨a,ha,A,pa,out⟩ := r.bound h (h.trans _ r.inner _ db) u me onto v mf
  obtain ⟨b,hb,C,pc,ins⟩ := r.earlier db
  have both : ∃ i, M.mem i φ ∧ ∃ W, M.atPair F i W ∧ M.sub D W ∧
      ∀ x, M.mem x D → M.mem (M.app f x) W := by
    rcases r.hist.ord.2.2 _ _ ha hb with rfl|lt|lt
    · have eq := r.hist.unique (below_top ha) pa pc
      exact ⟨_,ha,_,pa,eq.symm ▸ ins,out⟩
    · exact ⟨_,hb,_,pc,ins,fun _ dx =>
        (r.hist.below (below_top hb) pc lt pa).2 _ (out _ dx)⟩
    · exact ⟨_,ha,_,pa,fun _ dx => (r.hist.below (below_top ha) pa lt pc).2 _ (ins _ dx),out⟩
  obtain ⟨i,hi,W,w,k,l⟩ := both
  have hj := r.lim _ hi
  have hm := r.lim _ hj
  obtain ⟨J,t⟩ := r.hist.exists_at (below_top hj)
  obtain ⟨L,g⟩ := r.hist.exists_at (below_top hm)
  refine (r.hist.read (at_top _ _) r.top v).mpr ⟨_,hm,_,g,fun z hz => ?_⟩
  obtain ⟨x,dx,rfl⟩ := mf.1 _ hz
  exact r.pair_next h hj t g (r.pair_next h hi w t (k _ dx) (k _ dx))
    (r.pair_next h hi w t (k _ dx) (l _ dx))

end RegularCut
end IU13B1.Neeman
