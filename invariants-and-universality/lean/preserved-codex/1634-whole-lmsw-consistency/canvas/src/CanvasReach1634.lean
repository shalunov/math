import CanvasInstall1634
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
namespace System
variable {g : System V}

theorem enlist (h : g.full.valid p) (s : Region V S g.T) :
    ∃ q, Refines g.full q p ∧ V.sub S (stages V q) := by
  let d := join V (stages V p) S
  let q := tile V d (vertices V p) (ink V p) (bits V p)
  have a : V.sub (stages V p) d := fun _ t => (join_iff _ _ _ _).mpr (.inl t)
  have b : Region V d g.T := ⟨fun _ t => ((join_iff _ _ _ _).mp t).elim
    (h.1.2.1.1 _) (s.1 _),join_bound (omegaInf V) h.1.2.1.2 s.2⟩
  have k : Strong V q p := by
    simp only [Strong,q,tile,stages,vertices,ink,bits,π₀_pair,π₁_pair]
    exact ⟨a,fun _ t => t,fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  refine ⟨q,⟨?_,h,k⟩,?_⟩
  · change Raw V _ _ _ ∧ Plan.rule _ _ _ _
    simp only [Raw,Plan.rule,q,tile,stages,vertices,ink,bits,π₀_pair,π₁_pair]
    refine ⟨⟨trivial,b,h.1.2.2.1,?_,h.1.2.2.2.2⟩,h.2.1,?_⟩
    · intro t ht
      obtain ⟨_,_,u,w,e⟩ := h.1.2.2.2.1 _ ht
      exact ⟨_,_,a _ u,w,e⟩
    intro z hz i y hy f l
    obtain ⟨x,w⟩ := h.2.2 _ hz _ _ hy f l
    exact ⟨persist x k (h.1.pt f).2 (h.1.pt l).2,persist w k (h.1.pt l).2 (h.1.pt f).2⟩
  simp only [q,tile,stages,π₀_pair]
  exact fun _ t => (join_iff _ _ _ _).mpr (.inr t)

theorem reach (h : g.full.valid p) (hi : V.mem i g.T) (hx : V.mem x V.omegaTwo)
    (hk : V.mem k V.omegaTwo) :
    ∃ q, Refines g.full q p ∧ ∃ z, V.mem z V.omegaTwo ∧ ¬V.mem z k ∧
      V.ev g.W z = x ∧ V.atPair (ink V q) i z := by
  let M := V.singleton i
  have s : Region V M g.T := ⟨fun _ t => (V.singleton_iff_mem _ _).mp t ▸ hi,
    finite_low (V.finite_single _) (omegaInf V)⟩
  obtain ⟨t,l,u⟩ := enlist h s
  have n := V.laws.omegaTwo_spec
  have b := join_bound (inf_one V) (next_low n hk)
    (IU16410.ZFCModel.trans l.1.1.2.2.1.2 (sub_bound (inf_sub (inf_one V))))
  obtain ⟨j,hj,w⟩ := regular (inf_one V) n (fun _ t =>
    ((join_iff _ _ _ _).mp t).elim (n.1.1.1 _ hk _) (l.1.1.2.2.1.1 _)) b
  obtain ⟨z,hz,f,o,m⟩ := g.rows.high _ _ _ hi hx hj
  have sub : V.sub j z := by
    intro y hy
    rcases n.1.1.2.2 _ _ hj hz with rfl|e|e
    · exact hy
    · exact (n.1.1.2.1 _ hz) _ e _ hy
    exact (f e).elim
  have tvalid := g.reduce l.1 (r:=z) (fun _ h => sub _ (w _ ((join_iff _ _ _ _).mpr (.inr h))))
  have ok (q) (_ : Refines (g.cut z) q t) : g.Good q M z V.empty V.empty := by
    intro a b _ x l
    exact ⟨fun h => (V.laws.empty_spec _ h).elim,fun _ _ c =>
      ((V.singleton_iff_mem _ _).mp c.1).trans ((V.singleton_iff_mem _ _).mp l.1).symm⟩
  obtain ⟨v,q,e,a,y⟩ := install hz tvalid u (fun _ h => (V.singleton_iff_mem _ _).mp h ▸ m) ok
  exact ⟨q,⟨g.below_full y,h,a.down.trans (Strong.trans e.2.2 l.2.2)⟩,
    z,hz,fun h => never (sub _ (w _ ((join_iff _ _ _ _).mpr (.inl h)))),g.labels _ _ hz hx o,
    (a.ink_eq _ _).mpr (.inr ⟨rfl,(V.singleton_iff_mem _ _).mpr rfl⟩)⟩
end System
end Canvas
end
end IU1634.Native
