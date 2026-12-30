import NeemanShiftedLevels
import IU13BGmWords
import IU13BLSize

/-! A fragment passed through elementary maps in both directions. In
particular all finite functions are present, even at nonstandard lengths. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {X P j n t W θ H : M.obj}

def Adjoins (M : ZFCModel.{0}) (X : M.obj) :=
  ∀ a, M.mem a X → ∀ b, M.mem b X → M.mem (M.adjoin a b) X

private def AddLaw (M : ZFCModel.{0}) (X : M.obj) :=
  ∀ a, M.mem a X → ∀ b, M.mem b X → ∃ c, M.mem c X ∧
    ∀ z, M.mem z X → (M.mem z c ↔ M.mem z a ∨ z = b)

private theorem add_iff (tr : M.isTrans X) : AddLaw M X ↔ Adjoins M X := by
  constructor
  · intro l a ax b bx
    obtain ⟨c,cx,w⟩ := l _ ax _ bx
    have e : c = M.adjoin a b := by
      apply M.laws.ext
      intro z
      rw [M.adjoin_iff]
      exact ⟨fun u => (w _ (tr _ cx _ u)).mp u,fun u =>
        (w _ (u.elim (tr _ ax _) (fun h => h.symm ▸ bx))).mpr u⟩
    exact e ▸ cx
  · exact fun d a ax b bx => ⟨_,d a ax b bx,fun _ _ => M.adjoin_iff _ _ _⟩

theorem adjoins_transfer (e : Elementary M X P j) (tx : M.isTrans X)
    (tp : M.isTrans P) (d : M.mem t X) : Adjoins M X ↔ Adjoins M P := by
  rw [←add_iff tx,←add_iff tp]
  exact e.transfer3 (((((member M 3 2).iff
    ((member M 3 0).or (equal M 3 1))).all 3 |>.some 2).all 1).all 0) d d d

theorem rank_adjoins (o : M.Ordinal θ) (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H) : Adjoins M (M.app H θ) := by
  intro a ax b bx
  obtain ⟨i,hi,s,u⟩ := SmallNames.common_bound o h ax bx
  have l := lim _ hi
  refine (h.2 _ (at_top _ _) _).mpr ⟨_,l,fun z hz => ?_⟩
  rcases (M.adjoin_iff _ _ _).mp hz with k|rfl
  · exact h.mono o (below_top l) (at_top _ _) _ (s _ k)
  exact (h.2 _ (below_top l) _).mpr ⟨_,at_top _ _,u⟩

structure FiniteCore (M : ZFCModel.{0}) (X : M.obj) : Prop where
  trans : M.isTrans X
  nat : M.mem M.omega X
  add : Adjoins M X

namespace FiniteCore
variable (h : FiniteCore M X)
include h

theorem up (e : Elementary M X P j) (tp : M.isTrans P) : FiniteCore M P := by
  refine ⟨tp,?_,(adjoins_transfer e h.trans tp h.nat).mp h.add⟩
  have io := e.map_ordinal tp h.nat M.omega_ord
  have m := (e.1.2 _ h.nat).1
  rcases ord_compare M.omega_ord io with sub|lt
  · have a := e.ordinal_sub_image h.trans tp h.nat M.omega_ord
    have f := M.laws.ext _ _ fun z => Iff.intro (sub z) (a z)
    exact f ▸ m
  exact tp _ m _ lt

theorem pair {a b : M.obj} (u : M.mem a X) (v : M.mem b X) : M.mem (M.pair a b) X := by
  have z := h.trans _ h.nat _ M.laws.infinity.1.1
  have e : M.adjoin (M.adjoin M.empty a) b = M.pair a b := by
    apply M.laws.ext
    intro x
    rw [M.adjoin_iff,M.adjoin_iff,M.laws.pair_spec,or_iff_right (M.laws.empty_spec _)]
  exact e ▸ h.add _ (h.add _ z _ u) _ v

theorem ordered {a b : M.obj} (u : M.mem a X) (v : M.mem b X) :
    M.mem (M.ordered a b) X := h.pair (h.pair u u) (h.pair u v)

theorem rows : ∀ n, M.mem n M.omega → ∀ f, M.Map f n X → M.mem f X := by
  refine M.induct (M.env X) (fun s => ∀ f, M.Map f (s 0) (s 1) → M.mem f (s 1))
    (by sets16410) ?_ ?_
  · intro f m
    have eq : f = M.empty := M.laws.ext _ _ fun _ =>
      ⟨fun q => (M.laws.empty_spec _ (m.1 _ q).choose_spec.1).elim,
        fun q => (M.laws.empty_spec _ q).elim⟩
    exact eq.symm ▸ h.trans _ h.nat _ M.laws.infinity.1.1
  intro n nw ih f m
  change M.Map f (M.succ n) X at m
  obtain ⟨g,t,u⟩ := IU13B.ModelBT.Wadge.restrict_map m (c := n) (fun _ l => below_top l)
  have e : f = M.adjoin g (M.ordered n (M.app f n)) := by
    apply M.laws.ext
    intro z
    rw [M.adjoin_iff]
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := m.1 _ hz
      rcases (M.mem_succ _ _).mp hi with l|rfl
      · have q := (t.2 _ l).2
        rw [map_at m (u _ q)]
        exact .inl q
      exact .inr rfl
    · rintro (z'|rfl)
      · exact u _ z'
      exact (m.2 _ (at_top _ _)).2
  rw [e]
  exact h.add _ (ih g t) _ (h.ordered (h.trans _ h.nat _ nw) (m.2 _ (at_top _ _)).1)

theorem words (w : M.sub W X) (nw : M.mem n M.omega) (m : M.Map t n W) :
    M.mem t X := h.rows _ nw _ ⟨m.1,fun _ hi => ⟨w _ (m.2 _ hi).1,(m.2 _ hi).2⟩⟩

end FiniteCore
end IU13B1.Neeman
