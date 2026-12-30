import B2ClassTuples
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {J : V.obj → Prop} {i j Z E G : V.obj}

theorem verticalClass.pairwise (z : verticalClass V B J)
    (x : J i) (y : J j) (ij : V.mem i j) (oi : V.Ordinal i) (oj : V.Ordinal j)
    (u : relativeLast V (sharpMarkedDefBase V B) i U)
    (w : relativeLast V (sharpMarkedDefBase V B) j W) :
    classElementary V.mem (fun a => V.mem a U) (fun a => V.mem a W) := by
  obtain ⟨O,C,E,S,p,t⟩ := sharp_actual_em_cut_frame oi u
  obtain ⟨O',C',E',S',q,_⟩ := sharp_actual_em_cut_frame oj w
  have l := sharp_marked_last_monotone oi oj u w (.inr ij)
  exact sharp_actual_em_pairwise_elementary l p.2 q.2
    (fun c a b m => z i j x y ij _ _ _ _ _ _ _ _ _ _ p q c a b ((t _).mpr m))

theorem low_successor_below (oi : V.Ordinal i)
    (u : relativeLast V (sharpMarkedDefBase V B) i U) (a : V.mem x i) (e : i = V.succ x)
    (l : V.mem y U) : ¬ V.mem x y := by
  obtain ⟨F,p,q⟩ := u
  have ox := ord_mem oi a
  obtain ⟨Y,G,g,r⟩ := sharp_marked_stage_exists V B x ox
  have same := sharp_marked_histories_overlap oi ox p g
  obtain ⟨_,_,rfl,m,b⟩ := p
  have t := (m.2 _ ((V.mem_succ _ _).mpr (.inl a))).2
  have f := sharp_marked_def_base_only_subsets ((b _ _ q).1 x _ a e t) _ l
  rw [same _ _ _ t r] at f
  exact fun k => not_self ((sharp_marked_stage_ordinals ox g _ r x ox).mp (f x k))

theorem verticalClass.limit (z : verticalClass V B J)
    (x : J i) (y : J j) (ij : V.mem i j) (oi : V.Ordinal i) (oj : V.Ordinal j) :
    ¬ ∃ k, V.mem k i ∧ i = V.succ k := by
  rintro ⟨k,a,e⟩
  obtain ⟨U,u⟩ := sharp_marked_stage_exists V B i oi
  obtain ⟨W,w⟩ := sharp_marked_stage_exists V B j oj
  have r := z.pairwise x y ij oi oj u w
  have b : V.mem k U := by
    obtain ⟨_,p,q⟩ := u
    exact (sharp_marked_stage_ordinals oi p _ q k (ord_mem oi a)).mpr a
  have c : V.mem i W := by
    obtain ⟨_,p,q⟩ := w
    exact (sharp_marked_stage_ordinals oj p _ q i oi).mpr ij
  have bad := (r.2 (fun _ => k) (fun _ => b) (.all (.imp (.mem 1 0) .bot))).mp
    (fun y l => low_successor_below oi u a e l)
  exact bad i c a

end IU13B2.Dyadic.InternalTree.Loom
