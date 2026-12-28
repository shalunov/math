import NativeProbe1634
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

def Reads (V : ZFCModel.{0}) (G : Set V.obj) (F i j : V.obj) :=
  ∃ q ∈ G, Has V q (V.app F i) j

theorem realized (g : Generic D.plain G) (h : o ∈ G)
    (z : (carrier D.ground_codes.plain g o).ZFC)
    (m : V.Map F V.omegaTwo v.c) {W : g.Domain}
    (w : IU1634.Syntax.LMSW.Product (carrier D.ground_codes.plain g o) W (inc g o V.omegaTwo) (inc g o V.omegaOne)) :
    ∃ R, (carrier D.ground_codes.plain g o).sub R W ∧
      ∀ i j, V.mem i V.omegaTwo → V.mem j V.omegaOne →
        ((carrier D.ground_codes.plain g o).atPair R (inc g o i) (inc g o j) ↔ Reads V G F i j) := by
  let c := D.ground_codes.plain
  let E := model c g o z
  obtain ⟨H,u,_,_⟩ := (world c g h).interpretation
  obtain ⟨R,s⟩ := E.defineRel E.omegaTwo E.omegaOne
    (fun i j => ∃ q, E.mem q (g.name H) ∧ Has E q (E.ev (inc g o F) i) j) (by
      apply DP.some
      apply DP.both
      · slots1634
      exact DP.atPair (ptsDF E (DF.here _))
        ((DF.const _ _).ev (DF.here _).up.up) (DF.here _).up)
  refine ⟨R,fun _ f => (w _).mpr (s.1 _ f),?_⟩
  intro i j hi hj
  have y : E.mem (inc g o i) E.omegaTwo := (inc_mem c g h _ _).mpr hi
  have t : E.mem (inc g o j) E.omegaOne := (inc_mem c g h _ _).mpr hj
  obtain ⟨fm,de⟩ := inc_map c g h m
  have eq : E.ev (inc g o F) (inc g o i) = inc g o (V.app F i) :=
    (ev_map (M:=E) fm y).trans (de i hi)
  have tr (q) (hq : q ∈ G) : Has E (inc g o q) (E.ev (inc g o F) (inc g o i)) (inc g o j)
      ↔ Has V q (V.app F i) j := by
    unfold Has
    rw [eq]
    erw [inc_pts g h z (g.valid _ hq)]
    exact inc_entry c g h _ _ _
  refine (s.2 _ _ y t).trans ?_
  constructor
  · rintro ⟨q,hq,b⟩
    obtain ⟨p,hp,rfl⟩ := (u g _).mp hq
    exact ⟨p,hp,(tr _ hp).mp b⟩
  · rintro ⟨p,hp,b⟩
    exact ⟨_,(u g _).mpr ⟨p,hp,rfl⟩,(tr _ hp).mpr b⟩
end Lock
end
end IU1634.Native
