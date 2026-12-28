import NativeErase1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}
variable {v : Scale V} {D : Orders v}

variable {F o a b x y : V.obj} {P : Poset V} {G : Set V.obj}

def empty_at (P : Poset V) (o a A B q : V.obj) :=
  ∃ x, V.mem x A ∧ ¬∃ t y, Refines P t q ∧ V.mem y B ∧ mark P o a t x y

theorem empty_atDP (c : Coded V P) (o a A B : V.obj) :
    DP (singleC V) (empty_at P o a A B) := by
  unfold empty_at
  apply DP.some
  apply DP.both
  · slots1634
  apply DP.neg
  apply DP.some
  apply DP.some
  refine (refinesDP c (DF.here _).up (DF.input _).up.up.up).both (DP.both ?_ ?_)
  · slots1634
  exact markDP c o a (DF.here _).up (DF.here _).up.up (DF.here _)

theorem total_cone (c : Coded V P) (g : Generic P G) (h : o ∈ G)
    (m : (carrier c g o).Map (g.name a) (inc g o A) (inc g o B)) :
    ∃ p ∈ G, Total P o a A B p := by
  obtain ⟨p,hp,w|u⟩ := ground_decides c g (empty_atDP c o a A B)
  · obtain ⟨x,hx,n⟩ := w
    obtain ⟨hy,mv⟩ := m.2 (inc g o x) ((inc_mem c g h _ _).mpr hx)
    obtain ⟨y,hy,e⟩ := (inc_members g h _ _).mp hy
    rw [←e] at mv
    obtain ⟨q,hq,r⟩ := (seen_mark c g h _ _ _).mp mv
    obtain ⟨t,_,l,f⟩ := g.directed _ hp _ hq
    exact (n ⟨t,y,l,hy,InName.mono r f⟩).elim
  exact ⟨p,hp,fun _ l _ hx => Classical.byContradiction fun n => u _ l ⟨_,hx,n⟩⟩

theorem inc_pts (g : Generic D.plain G) (h : o ∈ G)
    (z : (carrier D.ground_codes.plain g o).ZFC) (hp : D.plain.valid p) :
    pts (model D.ground_codes.plain g o z) (inc g o p) = inc g o (pts V p) := by
  have e : p = mk V (lead V p) (upper V p) (V.ordered (dom V p) (pts V p)) :=
    (pieces hp).eq.trans (congrArg _ (row_eq (pieces hp).inner))
  rw [e]
  let E := model D.ground_codes.plain g o z
  have j (x y) : inc g o (V.ordered x y) = E.ordered (inc g o x) (inc g o y) :=
    inc_ordered D.ground_codes.plain g h x y
  change pts E _ = _
  simp only [pts,lower,res,mk,j,π₁_pair]
  erw [π₁_pair E,π₁_pair E,π₁_pair E]
end Lock
end
end IU1634.Native
