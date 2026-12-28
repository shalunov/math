import NativeDispute1634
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
open IU1634.Syntax.LMSW (Obstruction)

def Answer (D : Orders v) (G : Set V.obj) (o F T a b : V.obj) :=
  ∀ p ∈ G, ∀ i j x y, V.mem i V.omegaTwo → V.mem j V.omegaOne →
    mark D.plain o a p i x → mark D.plain o b p j y →
    (Reads V G F i j ↔ ∃ q ∈ G, V.atPair T (V.ordered x y) q)

theorem denied (g : Generic D.plain G) (m : V.Map F V.omegaTwo v.c)
    (ans : Answer D G o F T a b) :
    ∃ p ∈ G, Misses D.plain (Bad D o F T a b) p := by
  obtain ⟨p,hp,r|n⟩ := ground_decides D.ground_codes.plain g (badDP D o F T a b)
  · obtain ⟨i,j,x,y,hi,hj,k,l,d⟩ := r
    rw [ev_map m hi] at d
    have e := ans _ hp _ _ _ _ hi hj k l
    rcases d with ⟨u,b⟩|⟨n,s,z,w⟩
    · obtain ⟨q,hq,t⟩ := e.mp ⟨p,hp,u⟩
      obtain ⟨r,_,i,j⟩ := g.directed _ hp _ hq
      exact (b ⟨q,t,r,i,j⟩).elim
    obtain ⟨q,hq,t⟩ := e.mpr ⟨s,g.weaker _ hp _ w,z⟩
    obtain ⟨r,_,i,j⟩ := g.directed _ hp _ hq
    exact (n _ i (t.down j)).elim
  exact ⟨p,hp,n⟩

theorem obstruction (g : Generic D.plain G) (h : o ∈ G)
    (z : (carrier D.ground_codes.plain g o).ZFC) :
    Obstruction (carrier D.ground_codes.plain g o) (inc g o V.omegaTwo) (inc g o V.omegaOne) := by
  let c := D.ground_codes.plain
  let E := model c g o z
  obtain ⟨W,w⟩ := E.cartesian E.omegaTwo E.omegaOne
  refine ⟨W,w,?_⟩
  intro e
  obtain ⟨F,T,H⟩ := host D g h e
  obtain ⟨R,s,b⟩ := realized g h z H.map (W:=W) w
  refine ⟨R,s,?_⟩
  rintro ⟨f,k,fm,km,d⟩
  obtain ⟨a,rfl⟩ := (readback g).2.1 f
  obtain ⟨u,rfl⟩ := (readback g).2.1 k
  have ans : Answer D G o F T a u := by
    intro p hp i j x y hi hj mx my
    have l := (seen_mark c g h _ _ _).mpr ⟨p,hp,mx⟩
    have t := (seen_mark c g h _ _ _).mpr ⟨p,hp,my⟩
    have hx := (inc_mem c g h x V.omegaTwo).mp (pair_domain (M:=E) fm l).2
    have hy := (inc_mem c g h y V.omegaTwo).mp (pair_domain (M:=E) km t).2
    have r := d (inc g o i) (inc g o j) ((inc_mem c g h _ _).mpr hi) ((inc_mem c g h _ _).mpr hj)
    refine (b _ _ hi hj).symm.trans (r.trans ?_)
    erw [map_at (M:=E) fm l,map_at (M:=E) km t]
    exact H.read _ _ hx hy
  obtain ⟨p,hp,n⟩ := denied g H.map ans
  obtain ⟨r,hr,i⟩ := total_cone c g h (a:=a) (A:=V.omegaTwo) (B:=V.omegaTwo) fm
  obtain ⟨s,hs,j⟩ := total_cone c g h (a:=u) (A:=V.omegaOne) (B:=V.omegaTwo) km
  obtain ⟨q,hq,qr,qs⟩ := g.directed _ hr _ hs
  obtain ⟨l,hl,lp,lq⟩ := g.directed _ hp _ hq
  exact no_escape (o:=o) (a:=a) (b:=u) (g.valid _ hl) H.map H.inj H.avoids
    (fun _ m => i _ (m.trans (lq.trans qr))) (fun _ m => j _ (m.trans (lq.trans qs)))
    (fun _ m => n _ (m.trans lp))
end Lock
end
end IU1634.Native
