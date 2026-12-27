import IU8101Continuation

/-! The union of the prefix boxes with full cylinder inside O, lines
1556–1562. The boxes in the finite product chart have uniform dyadic
radius. All lengths and all precision parameters are internal. -/
open IU16410 IU823FO IU8111
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800

def Within (M : Model.{u}) (X Dm I O x : M.obj) :=
  ∃ k : N M, ∀ y, M.mem y (Part M X M.omega) →
    (∀ i : N M, M.mem i.v I → Close M (read M Dm i.v) k (read M x i.v) (read M y i.v)) →
    M.mem y O

def boxes (M : Model.{u}) (X Dm I O : M.obj) :=
  Chart.part M (Part M X I) (Within M X Dm I O)

theorem withinD (X Dm : M.obj) {I O x : Γ → M.obj} (a : V A I) (b : V A O) (v : V A x) :
    D A (fun z => Within M X Dm (I z) (O z) (x z)) := by
  unfold Within Close Sets.atPair
  fd

theorem boxesV (X Dm : M.obj) {I O : Γ → M.obj} (a : V A I) (b : V A O) :
    V A (fun z => boxes M X Dm (I z) (O z)) := by
  unfold boxes Chart.part
  apply V.pick (V.const _)
  apply D.all
  exact ((V.last _).mem (V.last _).up).iff
    (((V.last _).mem (partV X a.up.up)).and (withinD X Dm a.up.up b.up.up (V.last _)))

variable {X Dm C R I O x : M.obj}

theorem boxes_spec (M : Model.{u}) (X Dm I O x : M.obj) :
    M.mem x (boxes M X Dm I O) ↔ M.mem x (Part M X I) ∧ Within M X Dm I O x :=
  Chart.part_spec (withinD _ _ (V.const _) (V.const _) (V.root M)) _

theorem boxes_open (p : Codes M X Dm C R) (a : M.sub I M.omega) (O : M.obj) :
    (product M X Dm I).IsOpen ((product M X Dm I).test (boxes M X Dm I O)) := by
  intro x h
  obtain ⟨_,k,l⟩ := (boxes_spec _ _ _ _ _ _).mp h
  refine ⟨S k,fun y v => (boxes_spec _ _ _ _ _ _).mpr ⟨y.property,S k,fun z hz u => ?_⟩⟩
  apply l z hz
  intro i hi
  have cx := ((mem_part _ _ _ _).mp x.property).2 _ hi
  have cy := ((mem_part _ _ _ _).mp y.property).2 _ hi
  have cz := ((mem_part _ _ _ _).mp hz).2 _ (a _ hi)
  have t := p.atCoord i
  exact t.dense.2.2.2.2 _ _ _ _ cx cz cy (v i hi) (t.dist.flip cy cz (u i hi))

theorem boxes_borel (p : Codes M X Dm C R) (a : M.sub I M.omega) (O : M.obj) :
    (product M X Dm I).Borel ((product M X Dm I).test (boxes M X Dm I O)) :=
  (test_open ((V.root M).mem (V.const _)) (boxes_open p a O)).borel

theorem boxes_inside (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (hx : M.mem x (Part M X M.omega))
    (h : M.mem (rest M I x) (boxes M X Dm I O)) : M.mem x O := by
  obtain ⟨_,k,l⟩ := (boxes_spec _ _ _ _ _ _).mp h
  apply l _ hx
  intro i hi
  rw [(rest_spec _ _ _).2 i.v hi]
  have s := ((mem_part _ _ _ _).mp hx).2 _ (a i.v hi)
  have t := (p.atCoord i).dist
  exact (t.balls _ _ _ s s).mpr (t.diag _ _ s)

theorem boxes_monotone {J : M.obj} (a : M.sub I J) (b : M.sub J M.omega)
    (hx : M.mem x (Part M X M.omega))
    (h : M.mem (rest M I x) (boxes M X Dm I O)) :
    M.mem (rest M J x) (boxes M X Dm J O) := by
  obtain ⟨_,k,l⟩ := (boxes_spec _ _ _ _ _ _).mp h
  refine (boxes_spec _ _ _ _ _ _).mpr ⟨rest_mem b hx,k,fun y hy w => l _ hy (fun i hi => ?_)⟩
  rw [(rest_spec _ _ _).2 _ hi,← (rest_spec M J x).2 _ (a _ hi)]
  exact w i (a _ hi)

theorem exhaust (p : Codes M X Dm C R)
    (o : (piChart M X Dm M.omega).IsOpen ((piChart M X Dm M.omega).test O))
    (hx : M.mem x (Part M X M.omega)) (n : N M) :
    M.mem x O ↔ ∃ m : N M, n < m ∧
      M.mem (rest M (initial M m.v) x) (boxes M X Dm (initial M m.v) O) := by
  constructor
  · intro h
    obtain ⟨k,v⟩ := o ⟨x,hx⟩ h
    let m := S (plus n k)
    have l : n < m := ltS.mpr (leP _ _)
    have e : k < m := ltS.mpr (leQ _ _)
    refine ⟨m,l,(boxes_spec _ _ _ _ _ _).mpr ⟨rest_mem (prefix_sub m) hx,k,
      fun y hy w => v ⟨y,hy⟩ (fun i _ hi => ?_)⟩⟩
    have u := (lt_prefix m i).mpr (tll hi (Or.inr e))
    have t := w i u
    rw [(rest_spec _ _ _).2 _ u] at t
    exact t
  · rintro ⟨m,_,t⟩
    exact boxes_inside p (prefix_sub m) hx t

/-- One table for a full sequence of open sets. With a decreasing
sequence the same table gives the boxes used in the printed proof. -/
theorem boxes_table (p : Codes M X Dm C R) (L : M.obj)
    (o : ∀ n : N M, let B := piChart M X Dm M.omega
      B.IsOpen (B.test (read M L n.v))) :
    ∃ U, On M M.omega U ∧
      (∀ n m : N M, let I := initial M m.v
        let W := read M U (cp n m).v
        W = boxes M X Dm I (read M L n.v) ∧
        (product M X Dm I).IsOpen ((product M X Dm I).test W) ∧
        (product M X Dm I).Borel ((product M X Dm I).test W)) ∧
      ∀ n : N M, ∀ x, M.mem x (Part M X M.omega) →
        (M.mem x (read M L n.v) ↔ ∃ m : N M, n < m ∧
          M.mem (rest M (initial M m.v) x) (read M U (cp n m).v)) := by
  let i := Num.norm (V.root M)
  obtain ⟨U,h⟩ := IU641.FO.seq_exists (x:=fun j : N M =>
    boxes M X Dm (initial M (hi j).v) (read M L (lo j).v))
    (boxesV X Dm (prefixV i.hi.v) ((V.const L).rd i.lo.v))
  have v (n m : N M) : read M U (cp n m).v =
      boxes M X Dm (initial M m.v) (read M L n.v) := by
    rw [IU641.FO.seq_read h,lo_cp,hi_cp]
  refine ⟨U,(on_omega M U).mpr ?_,fun n m => ?_,fun n x hx => ?_⟩
  · intro z
    rw [h]
    exact exists_congr fun j => by dsimp only; rw [IU641.FO.seq_read h]
  · dsimp only
    rw [v]
    exact ⟨rfl,boxes_open p (prefix_sub m) _,boxes_borel p (prefix_sub m) _⟩
  · rw [exhaust p (o n) hx n]
    exact exists_congr fun m => by rw [v]

end IU8101.FO
