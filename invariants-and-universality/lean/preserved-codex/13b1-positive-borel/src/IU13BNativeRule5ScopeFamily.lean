import IU13BNativeRule5ScopeLeastFamily

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

variable {U n X Y S R D E L K i j : V.obj}

/-- All witnesses for an atomic comparison occur in the assignment
itself. No assignment outside U can occur in either side. -/
private theorem ambient_atom (tu : V.isTrans U) (su : V.mem S U)
    (c : codes V n X S) (dp : V.mem D (V.power S))
    (ni : V.mem i n) (nj : V.mem j n) (b : Prop)
    (a : (b ∧ Equality V U S D i j) ∨ (¬ b ∧ Membership V U S D i j)) :
    atom V S D i j b := by
  intro s
  have ds := (V.laws.power_spec _ _).mp dp
  constructor
  · intro sd
    have ss := ds _ sd
    have sm := (c _).mp ss
    refine ⟨ss,?_⟩
    rcases a with ⟨b',a⟩|⟨b',a⟩
    · obtain ⟨_,x,_,y,_,ix,jy,eq⟩ := (a _ (tu _ su _ ss)).mp sd
      exact .inl ⟨b',(map_at sm ix).trans (eq.trans (map_at sm jy).symm)⟩
    · obtain ⟨_,x,_,y,_,ix,jy,m⟩ := (a _ (tu _ su _ ss)).mp sd
      exact .inr ⟨b',by rw [map_at sm ix,map_at sm jy]; exact m⟩
  · rintro ⟨ss,r⟩
    have us := tu _ su _ ss
    have sm := (c _).mp ss
    have ix := (sm.2 _ ni).2
    have jy := (sm.2 _ nj).2
    have xu := derived_edge_mem tu us ix
    have yu := derived_edge_mem tu us jy
    rcases a with ⟨b',a⟩|⟨b',a⟩
    · exact (a _ us).mpr ⟨ss,_,xu,_,yu,ix,jy,(r.resolve_right (fun k => k.1 b')).2⟩
    · exact (a _ us).mpr ⟨ss,_,xu,_,yu,ix,jy,(r.resolve_left (fun k => b' k.1)).2⟩

private theorem ambient_minus (tu : V.isTrans U) (su : V.mem S U)
    (lp : V.mem L (V.power S)) (l : Minus V U S D L) : minus V S D L :=
  fun s => ⟨fun sl => (l _ (tu _ su _ ((V.laws.power_spec _ _).mp lp _ sl))).mp sl,
    fun r => (l s (tu _ su _ r.1)).mpr r⟩

private theorem ambient_meet (tu : V.isTrans U) (su : V.mem S U)
    (dp : V.mem D (V.power S)) (lp : V.mem L (V.power S))
    (l : Meet V U D E L) : meet V D E L :=
  fun s => ⟨fun sl => (l _ (tu _ su _ ((V.laws.power_spec _ _).mp lp _ sl))).mp sl,
    fun r => (l s (tu _ su _ ((V.laws.power_spec _ _).mp dp _ r.1))).mpr r⟩

private theorem ambient_project (tu : V.isTrans U) (su : V.mem S U) (c : codes V n X S)
    (dp : V.mem D (V.power S)) (lp : V.mem L (V.power S))
    (p : Project V U n S D i L) : project V n X D i L := by
  intro s
  constructor
  · intro sl
    have us := tu _ su _ ((V.laws.power_spec _ _).mp lp _ sl)
    obtain ⟨ss,t,td,h⟩ := (p _ us).mp sl
    have sm := (c _).mp ss
    have tm := (c _).mp ((V.laws.power_spec _ _).mp dp _ td)
    refine ⟨t,td,sm,tm,?_⟩
    intro j nj ne
    obtain ⟨x,_,sj,tj⟩ := h _ nj ne
    exact (map_at sm sj).trans (map_at tm tj).symm
  · rintro ⟨t,td,sm,tm,agree⟩
    have ss := (c _).mpr sm
    have us := tu _ su _ ss
    refine (p _ us).mpr ⟨ss,t,td,?_⟩
    intro j nj ne
    have sj := (sm.2 _ nj).2
    exact ⟨_,derived_edge_mem tu us sj,sj,by rw [agree _ nj ne]; exact (tm.2 _ nj).2⟩

/-- A genuinely closed comparison algebra satisfies the scoped
operations, including projection along any internal coordinate. -/
theorem family_of_closed (tu : V.isTrans U) (su : V.mem S U) (ru : V.mem R U)
    (s : codes V n X S) (r : codes V n Y R) (k : Closed V n X Y S R K) :
    Family V U n S R (V.power S) (V.power R) K := by
  refine ⟨?_,?_,?_,?_⟩
  · intro d dp e ep i ni j nj a
    apply k.atoms _ _ ni nj
    rcases a with ⟨x,y⟩|⟨x,y⟩
    · exact .inl ⟨ambient_atom tu su s dp ni nj True (.inl ⟨trivial,x⟩),
        ambient_atom tu ru r ep ni nj True (.inl ⟨trivial,y⟩)⟩
    · exact .inr ⟨ambient_atom tu su s dp ni nj False (.inr ⟨id,x⟩),
        ambient_atom tu ru r ep ni nj False (.inr ⟨id,y⟩)⟩
  · intro d _ e _ l lp w wp de dl ew
    exact k.neg _ _ de _ _ (ambient_minus tu su lp dl) (ambient_minus tu ru wp ew)
  · intro d dp e ep l _ w _ p pp q qp de lw a b
    exact k.conj _ _ _ _ de lw _ _ (ambient_meet tu su dp pp a) (ambient_meet tu ru ep qp b)
  · intro d dp e ep l lp w wp i ni de a b
    exact k.some _ ni _ _ de _ _ (ambient_project tu su s dp lp a)
      (ambient_project tu ru r ep wp b)

end IU13B1.RankClock.Rule5.Scope
