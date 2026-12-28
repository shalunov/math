import CanvasPath1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
namespace Target
open IU1634.Native.Canvas.System
variable {a : Target V} {g : System V} {M : V.obj}

theorem collect_path (s : a.Ready g) (sz : V.AtMost A V.omega)
    (ok : ∀ t, V.mem t A → ∃ x, a.step g x t)
    (line : ∀ p q, V.mem p A → V.mem q A → Line V p q)
    (bound : ∀ p, V.mem p A → V.sub (vertices V p) r) :
    ∃ q, (g.cut r).valid q ∧ a.correct q ∧ ∀ p, V.mem p A → Strong V q p := by
  let b := tile V a.S V.empty V.empty V.empty
  let B := join V A (V.singleton b)
  have i (t) : V.mem t B ↔ V.mem t A ∨ t = b := by unfold B;rw [join_iff,V.singleton_iff_mem]
  have j : V.sub A B := fun _ h => (i _).mpr (.inl h)
  have e : V.mem b B := (i _).mpr (.inr rfl)
  have hb := g.top r s.stages
  have step (t) (ht : V.mem t B) : (g.cut r).valid t ∧ a.correct t := by
    rcases (i _).mp ht with l|rfl
    · obtain ⟨_,_,m,_,f,_⟩ := ok _ l
      exact ⟨g.reduce m (bound _ l),f⟩
    refine ⟨hb,?_⟩
    simp only [correct,present,b,tile,stages,vertices,π₀_pair,π₁_pair]
    exact ⟨fun _ l => l,fun _ _ _ h => (V.laws.empty_spec _ h.2).elim,
      fun _ _ h => (V.laws.empty_spec _ h.2).elim⟩
  have bot (t) (ht : V.mem t B) : Refines (g.cut r) t b := by
    refine ⟨(step _ ht).1,hb,?_⟩
    change Strong V t b
    simp only [Strong,b,tile,stages,vertices,π₀_pair,π₁_pair]
    exact ⟨(step _ ht).2.1,fun _ h => (V.laws.empty_spec _ h).elim,
      fun _ _ _ h => (V.laws.empty_spec _ h).elim,fun _ _ h => (V.laws.empty_spec _ h).elim⟩
  have d : Descending (g.cut r) B := by
    intro x y hx hy
    rcases (i _).mp hx with a|rfl
    swap
    · exact .inr (bot _ hy)
    rcases (i _).mp hy with u|rfl
    · exact (line _ _ a u).imp (fun l => ⟨(step _ hx).1,(step _ hy).1,l⟩)
        (fun l => ⟨(step _ hy).1,(step _ hx).1,l⟩)
    exact .inl (bot _ hx)
  have m := join_bound (omegaInf V) sz (finite_low (V.finite_single b) (omegaInf V))
  obtain ⟨q,v,l,u⟩ := g.limit m e d bot
  refine ⟨q,v,⟨fun _ h => (l _ e).1 _ ((step _ e).2.1 _ h),?_,?_⟩,fun _ h => l _ (j _ h)⟩
  · intro x y hx hy
    obtain ⟨t,ht,k⟩ := u _ hy.2
    have c := (step _ ht).2
    exact ((l _ ht).2.2.1 _ _ (c.1 _ hx) k).trans (c.2.1 _ _ hx ⟨hy.1,k⟩)
  intro x y hx hy f
  obtain ⟨t,ht,k⟩ := u _ hx.2
  obtain ⟨w,hw,n⟩ := u _ hy.2
  rcases d _ _ ht hw with a|a
  · have z := a.2.2.2.1 _ n
    exact ((l _ ht).2.2.2 _ _ k z).trans ((step _ ht).2.2.2 _ _ ⟨hx.1,k⟩ ⟨hy.1,z⟩ f)
  have z := a.2.2.2.1 _ k
  exact ((l _ hw).2.2.2 _ _ z n).trans ((step _ hw).2.2.2 _ _ ⟨hx.1,z⟩ ⟨hy.1,n⟩ f)

theorem combine (s : a.Ready g)
    (dom : ∀ x y, V.atPair a.F x y → V.mem x a.D ∧ V.mem y a.D) :
    ∃ p, g.full.valid p ∧ a.correct p ∧ V.sub a.D (vertices V p) := by
  obtain ⟨A,z,u,l,m⟩ := path s
  let missing := fun x => ¬∃ t, V.mem t A ∧ V.mem x (vertices V t)
  obtain ⟨B,b⟩ := V.defineSet a.D missing (by
    apply DP.neg
    apply DP.some
    exact (DP.mem (DF.here _) (DF.const _ A)).both
      (DP.mem (DF.input _).up (vtDF V (DF.here _))))
  have hit (x) (hx : V.mem x a.D) : ∃ t, V.mem t A ∧ V.mem x (vertices V t) := by
    by_contra no
    obtain ⟨r,h,n⟩ := V.laws.foundation B (nonempty_set ((b x).mpr ⟨hx,no⟩))
    obtain ⟨d,f⟩ := (b _).mp h
    have bound (t) (ht : V.mem t A) : V.sub (vertices V t) r := by
      obtain ⟨y,j,_,w,_,v⟩ := u _ ht
      have sub := (inf_two V).1.1
      have yr : V.mem y r := by
        rcases sub.2.2 _ _ (s.vertices.1 _ j) (s.vertices.1 _ d) with e|e|e
        · exact (f ⟨_,ht,v _ d ((V.mem_succ _ _).mpr (.inr e.symm))⟩).elim
        · exact e
        exact (f ⟨_,ht,v _ d ((V.mem_succ _ _).mpr (.inl e))⟩).elim
      exact fun _ e => Face.within_sub (ord_mem sub (s.vertices.1 _ d)) yr _ (w _ e)
    obtain ⟨p,k,c,t⟩ := collect_path s z u l bound
    have all : a.through p r := by
      intro x y i
      by_contra miss
      exact n _ i ((b _).mpr ⟨y,fun ⟨_,a,o⟩ => miss ((t _ a).2.1 _ o)⟩)
    obtain ⟨q,v,j,w,e⟩ := advance s k c all d dom
    have hq := m _ _ ⟨d,g.below_full v,v.2.1,w,e⟩ fun _ ht =>
      ⟨fun hr => f ⟨_,ht,hr⟩,j.trans (t _ ht)⟩
    exact f ⟨_,hq,e _ d ((V.mem_succ _ _).mpr (.inr rfl))⟩
  obtain ⟨q,v,w,t⟩ := collect_path s z u l (r:=V.omegaTwo) (by
    intro p hp
    obtain ⟨_,_,i,_⟩ := u _ hp
    exact i.2.1)
  refine ⟨q,v,w,?_⟩
  intro x hx
  obtain ⟨_,a,o⟩ := hit _ hx
  exact (t _ a).2.1 _ o
end Target
end Canvas
end
end IU1634.Native
