import GroundLadder1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}

variable (c : Coded V P) (g : Generic P G) (h : o ∈ G) (z : (carrier c g o).ZFC)
include h

theorem closes_of_entries (u : Ladder V l) {F : g.Domain}
    (m : (carrier c g o).Map F (inc g o V.omegaTwo) (inc g o V.omegaTwo))
    (read : ∀ i, V.mem i V.omegaOne → ∀ x y, V.mem x (V.ev l i) → V.mem y V.omegaTwo →
      (carrier c g o).atPair F (inc g o x) (inc g o y) → V.mem y (V.ev l i)) :
    Closes (model c g o z) F (inc g o l) := by
  let E := model c g o z
  intro i hi
  obtain ⟨b,hb,rfl⟩ := (inc_members g h V.omegaOne _).mp hi
  have e := Tail.checked_ev c g h z u.1.1 hb
  rw [e]
  intro x hx
  obtain ⟨a,ha,rfl⟩ := (inc_members g h (V.ev l b) _).mp hx
  have mem := (inf_two V).1.1.1 _ (ev_mem u.1.1 hb) _ ha
  have low : (carrier c g o).mem (inc g o a) (inc g o V.omegaTwo) := (inc_mem c g h _ _).mpr mem
  obtain ⟨y,hy,t⟩ := (inc_members g h V.omegaTwo _).mp (m.2 _ low).1
  change E.mem (E.ev F (inc g o a)) (inc g o (V.ev l b))
  rw [ev_map (M:=E) (x:=inc g o a) m low]
  change g.mem ((carrier c g o).app F (inc g o a)) (inc g o (V.ev l b))
  rw [←t]
  exact (inc_mem c g h _ _).mpr (read _ hb _ _ ha hy (t.symm ▸ (m.2 _ low).2))

theorem projected_guess (v : Scale V) (l₀ : Layer P Q) (d : Coded V Q)
    (cl : ClosedAt Q V.omegaOne) (sz : V.AtMost D V.omegaTwo)
    (u : ∀ l, V.mem l D ↔ Ladder V l) : Guesses (model c g o z) (inc g o D) := by
  refine ⟨bound_inc c g h sz,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (inc_members g h _ _).mp hx
    exact inc_ladder c g h z ((u _).mp hi)
  intro F m
  obtain ⟨a,rfl⟩ := (readback g).2.1 F
  obtain ⟨p,hp,j⟩ := unique_cone (A:=V.omegaTwo) (B:=V.omegaTwo) c g h m
  obtain ⟨r,hr,l,hl,k⟩ := g.meet_below hp
    (ground_decides c g (capturedDP l₀ c d o a D))
    (fun _ i => capture l₀ v c d cl (fun _ b => j _ (b.trans i)) i.1 (fun _ => (u _).mpr))
  refine ⟨inc g o l,(inc_mem c g h _ _).mpr hl,closes_of_entries c g h z ((u _).mp hl) m ?_⟩
  intro i hi x y hx hy e
  obtain ⟨q,hq,w⟩ := (seen_mark c g h a _ _).mp e
  obtain ⟨t,_,b,b'⟩ := g.directed _ hr _ hq
  exact k _ hi _ _ _ b (l₀.mono _ _ b) hx hy (InName.mono w b')

omit h in
theorem locked_guess {v : Scale V} {D : Orders v} (a : D.Choices)
    (sz : V.AtMost S V.omegaTwo) (u : ∀ l, V.mem l S ↔ Ladder V l) :
    Guesses (stage a) (inc a.minimal.right (base V) S) := by
  obtain ⟨l⟩ := bare_layer D
  exact projected_guess D.ground_codes.locks a.minimal.right ((a.minimal.factor _ _).mp a.top₀).2
    (block_scale a).1 v l (row_coded _ _ _ _) (outer_closed v) sz u

end IU1636.Relative
