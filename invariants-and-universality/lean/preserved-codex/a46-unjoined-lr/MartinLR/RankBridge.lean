import MartinLR.HypBridge
import MartinLR.OrderBase
import MartinLR.Weighted

/-! The weighted ordering is fixed before the fresh tape. This is
an input-weighted statement, with no selector for the stream assumed. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Cofinal AboveJump cone_cofinal)
open FirstJump.Minima.Internal (LexLE RandomMinimum EffectivelyClosed uniform_of_le vanLambalgen)
noncomputable section
namespace MartinLR
open Classical Computes Hyp
universe u
variable {M : Model.{u}} {x a m o K B : Real M} {P : Real M → Prop} {F : Real M → M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {y z t r A : Real M} {Γ : Type u} {C : Ctx M Γ} {X Y : Γ → Real M}
open Weighted (Ranked FiniteCost Ordering)

def RankOrder (K x r : Real M) := Ranked x (hierarchy K x) r

theorem rankOrderD (K : Real M) (a : RV C X) (b : RV C Y) :
    D C (fun t => RankOrder K (X t) (Y t)) :=
  Weighted.rankedD a (hierarchyD (RV.const K) a) b

theorem rankOrder_inv (h : Full K) (l : TLe K x) (e : degree x = degree y)
    (q : RankOrder K x r) : RankOrder K y r := by
  have u := (degree_eq _ _).mp (hierarchy_inv h.1 l e)
  have v := (degree_eq _ _).mp e
  exact (Weighted.ranked_equiv v.1 v.2 u.1 u.2).mp q

theorem stream_order (s : StreamAt (Upper K) F x) : RankedAt (RankOrder K) F x :=
  stream_ranks s (fun _ _ _ p lr => Weighted.ranked_fixed p.2.2 lr)

theorem order_cone (ad : AD M) (f : DegreeMap F) (k : Full K)
    (s : Cofinal (RankedAt (RankOrder K) F)) :
    OnCone (fun x => TLe K x ∧ RankedAt (RankOrder K) F x) :=
  ranks_above ad f K (fun a b => rankOrderD K a b)
    (fun _ _ _ l e p => rankOrder_inv k l e p) s

def FreshAt (K : Real M) (F : Real M → M.obj) (x : Real M) :=
  ∃ r : Real M, MartinLof x r ∧ MartinLof (jump x) r ∧
    (∀ A, F x = degree A → TLe r A) ∧
    ∃ G : Fn M, Computes (bit (hierarchy K x)) G ∧
      (∀ n, Ordering n (G n)) ∧ FiniteCost x r G ∧
      ∀ l, Thin (fun t => ¬FiniteCost (join x t) r G) l

theorem fresh_at (a : FirstJump.Internal.Above F x) (p : Preserves F x)
    (s : RankedAt (RankOrder K) F x) : FreshAt K F x := by
  obtain ⟨v,r,e,d,h,g⟩ := s
  exact ⟨r,h,p.jump_random e (above_rep a e) d h,
    fun A z => d.trans ((degree_eq _ _).mp (e.symm.trans z)).1,Weighted.ranked_fresh g⟩

theorem fresh_cone (ad : AD M) (f : DegreeMap F) (k : Full K)
    (a : OnCone (FirstJump.Internal.Above F)) (p : OnCone (Preserves F))
    (s : Cofinal (RankedAt (RankOrder K) F)) :
    OnCone (fun x => TLe K x ∧ FreshAt K F x) := by
  apply cone_map (onCone_inter (order_cone ad f k s) (onCone_inter a p))
  rintro x ⟨⟨l,z⟩,u,r⟩
  exact ⟨l,fresh_at u r z⟩

/-- The stronger output-weighted estimate from the actual LR bound.
The ordering sequence and all its estimates are simultaneous. -/
theorem output_order (s : StreamAt (Upper K) F x) :
    ∃ A B r, F x = degree A ∧ Upper K x B ∧ LR A B ∧ TLe r A ∧
      MartinLof x r ∧ MartinLof (jump x) r ∧
      ∃ G : Fn M, Computes (bit (jump (jump B))) G ∧ Computes (bit (hierarchy K x)) G ∧
        (∀ n, Ordering n (G n)) ∧ FiniteCost (join x r) r G ∧ FiniteCost x r G ∧
        ∀ l, Thin (fun t => ¬FiniteCost (join x t) r G) l := by
  obtain ⟨A,B,r,e,_,d,h,j,b,v,l,_⟩ := s
  obtain ⟨G,g,o,m⟩ := Weighted.weighted_ranks l (join_r x r)
  have q := Weighted.monotone (join_l x r) g.1 m
  exact ⟨A,B,r,e,b,v,d,h,j,G,g,Computes.trans b.2.2 g,o,m,q,Weighted.fresh g.1 q⟩

end MartinLR
