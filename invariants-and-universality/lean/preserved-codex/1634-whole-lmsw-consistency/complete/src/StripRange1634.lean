import StripMixture1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Strip
open Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
open IU1634.Syntax.LMSW (Square)

variable {U I N D E M w i' j' : V.obj}
open Glass.System (assemble)
namespace Grid
variable {s : Grid V}

theorem range (g : Generic s.order G) (h : o ∈ G) {f : g.Domain}
    (m : (space g h).Map f (space g h).omega (inc g o B)) :
    ∃ U, V.sub U B ∧ V.AtMost U V.omega ∧
      ∀ n, (space g h).mem n (space g h).omega → ∃ x, V.mem x U ∧
        (space g h).app f n = inc g o x := by
  obtain ⟨R,r,l⟩ := graph_cover s.code g h s.chain (A:=V.omega) (B:=B) m
  obtain ⟨U,u⟩ := V.defineSet B (fun x => ∃ n, V.mem n V.omega ∧ V.atPair R n x) (by cells1634)
  have v : V.sub U B := fun _ t => ((u _).mp t).1
  refine ⟨U,v,?_,?_⟩
  · apply cover_bound (r:=R) (omegaInf V) (V.refl_bound _) (fun _ t => ((u _).mp t).2)
    intro n hn X e
    apply l _ hn
    intro x
    rw [e]
    exact ⟨fun t => ⟨v _ t.1,t.2⟩,fun t => ⟨(u _).mpr ⟨t.1,_,hn,t.2⟩,t.2⟩⟩
  intro n hn
  obtain ⟨i,hi,rfl⟩ := (inc_members g h V.omega _).mp hn
  obtain ⟨a,b⟩ := m.2 _ hn
  obtain ⟨x,hx,j⟩ := (inc_members g h B _).mp a
  rw [←j] at b
  exact ⟨_,(u _).mpr ⟨hx,_,hi,r _ _ hi hx b⟩,j.symm⟩

theorem sequence (g : Generic s.order G) (h : o ∈ G) (hi : V.mem i V.omegaTwo)
    (d : s.Banks i B) {f : g.Domain} (m : (space g h).Map f (space g h).omega (inc g o B)) :
    ∃ T, V.mem T B ∧ ∀ j, V.mem j V.omegaOne →
      (Reads V G T j ↔ ∃ n, (space g h).mem n (space g h).omega ∧
        ∃ p ∈ G, (space g h).atPair ((space g h).app f n) (inc g o j) (inc g o p)) := by
  let E := space g h
  obtain ⟨U,u,b,v⟩ := range g h m
  obtain ⟨Y,y⟩ := E.defineSet (inc g o B) (fun x => ∃ n, E.mem n E.omega ∧ E.atPair f n x)
    (by cells1634)
  obtain ⟨W,w⟩ := V.cartesian U s.C
  obtain ⟨R,r,t,k⟩ := nice_table s.code s.chain (omegaInf V) b s.cond w g o Y
  obtain ⟨T,e,q⟩ := mixture g hi d u b w r t
  refine ⟨_,e,?_⟩
  intro j hj
  rw [q _ hj]
  constructor
  · rintro ⟨A,a,z,p,hp,l⟩
    obtain ⟨_,n,hn,f₀⟩ := (y (inc g o A)).mp ((k _ a).mpr z)
    refine ⟨_,hn,_,hp,?_⟩
    rw [map_at m f₀]
    exact (inc_entry s.code g h _ _ _).mpr l
  rintro ⟨n,hn,p,hp,l⟩
  obtain ⟨A,a,m'⟩ := v _ hn
  rw [m'] at l
  refine ⟨A,a,(k _ a).mp ((y (inc g o A)).mpr ⟨(inc_mem s.code g h _ _).mpr (u _ a),_,hn,?_⟩),
    _,hp,(inc_entry s.code g h _ _ _).mp l⟩
  rw [←m']
  exact (m.2 _ hn).2

end Grid
end Strip
end
end IU1634.Native
