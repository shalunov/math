import FirstFragment
/-! The conditional side of the union construction uses an injection
belonging to the candidate itself. Keep the left value on overlaps. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.FirstTrace
variable {V M : ZFCModel.{0}}


variable {U A B : V.obj}

theorem small_union (c : Fragment V U) (a : SmallIn V U A) (b : SmallIn V U B) :
    SmallIn V U (V.sUnion (V.pair A B)) := by
  obtain ⟨ha,f,hf,m,i⟩ := a
  obtain ⟨hb,g,hg,n,j⟩ := b
  obtain ⟨d,o,hd,ho,md,mo,id',io,disj⟩ := c.split
  obtain ⟨l,hl,ml,u⟩ := c.compose hf hd m md
  obtain ⟨r,hr,mr,v⟩ := c.compose hg ho n mo
  obtain ⟨P,hP,prod⟩ := c.product ha c.omega
  obtain ⟨w,hw,cut⟩ := c.diff hr hP
  let C := V.sUnion (V.pair A B)
  let h := V.sUnion (V.pair l w)
  have right (x y) (e : V.atPair w x y) : V.atPair r x y ∧ ¬ V.mem x A := by
    obtain ⟨s,k⟩ := (cut _).mp e
    exact ⟨s,fun t => k ((product_entry prod _ _).mpr ⟨t,(pair_domain mr s).2⟩)⟩
  have leftValue (x) (hx : V.mem x A) : V.app h x = V.app l x := by
    apply V.laws.application _ _ _ ((union_iff V l w _).mpr (.inl (ml.2 _ hx).2))
    intro y e
    rcases (union_iff V l w _).mp e with t|t
    · exact (map_at ml t).symm
    · exact ((right _ _ t).2 hx).elim
  have rightPair (x) (hx : V.mem x B) (out : ¬ V.mem x A) :
      V.atPair h x (V.app r x) := by
    exact (union_iff V l w _).mpr (.inr ((cut _).mpr ⟨(mr.2 _ hx).2,
      fun t => out ((product_entry prod _ _).mp t).1⟩))
  have rightValue (x) (hx : V.mem x B) (out : ¬ V.mem x A) : V.app h x = V.app r x := by
    apply V.laws.application _ _ _ (rightPair _ hx out)
    intro y e
    rcases (union_iff V l w _).mp e with t|t
    · exact (out (pair_domain ml t).1).elim
    · exact (map_at mr (right _ _ t).1).symm
  have graph : V.Map h C V.omega := by
    constructor
    · intro t ht
      rcases (union_iff V l w _).mp ht with z|z
      · obtain ⟨x,hx,rfl⟩ := ml.1 _ z
        exact ⟨x,(union_iff _ _ _ _).mpr (.inl hx),by rw [leftValue _ hx]⟩
      · obtain ⟨x,hx,rfl⟩ := mr.1 _ ((cut _).mp z).1
        exact ⟨x,(union_iff _ _ _ _).mpr (.inr hx),by rw [rightValue _ hx (right _ _ z).2]⟩
    · intro x hx
      by_cases z : V.mem x A
      · rw [leftValue _ z]
        exact ⟨(ml.2 _ z).1,(union_iff _ _ _ _).mpr (.inl (ml.2 _ z).2)⟩
      · have t := ((union_iff _ _ _ _).mp hx).resolve_left z
        rw [rightValue _ t z]
        exact ⟨(mr.2 _ t).1,rightPair _ t z⟩
  have classify (x) (hx : V.mem x C) :
      (V.mem x A ∧ V.app h x = V.app d (V.app f x)) ∨
      (V.mem x B ∧ V.app h x = V.app o (V.app g x)) := by
    by_cases z : V.mem x A
    · exact .inl ⟨z,(leftValue _ z).trans (u _ z)⟩
    · have t := ((union_iff _ _ _ _).mp hx).resolve_left z
      exact .inr ⟨t,(rightValue _ t z).trans (v _ t)⟩
  refine ⟨c.merge ha hb,h,c.merge hl hw,graph,?_⟩
  intro x y hx hy eq
  rcases classify x hx with ⟨s,p⟩|⟨s,p⟩ <;> rcases classify y hy with ⟨t,q⟩|⟨t,q⟩ <;>
    rw [p,q] at eq
  · exact i _ _ s t (id' _ _ (m.2 _ s).1 (m.2 _ t).1 eq)
  · exact (disj _ _ (m.2 _ s).1 (n.2 _ t).1 eq).elim
  · exact (disj _ _ (m.2 _ t).1 (n.2 _ s).1 eq.symm).elim
  · exact j _ _ s t (io _ _ (n.2 _ s).1 (n.2 _ t).1 eq)

end IU13B2.Dyadic.FirstTrace
