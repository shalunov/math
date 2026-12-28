import IU4102BoardWords

open IU16410 IU823FO IU4101ADRecoding IU311Internal Classical
noncomputable section
namespace IU4102.Native
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instBoardMem
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
variable {f D G a s t x y z P : M.obj} {m n d j w : N M}

open IU4101ClosedShapeCode

/-- Test the projection of one source word on a finite initial segment of
board slots. The second alternative asks for exact equality of all the
payloads on those slots. -/
def BoardAlternative (f D : M.obj) (n w j : N M) (x : M.obj) : Prop :=
  (∃ d : N M, ¬ ∃ s y, IU4102.val f s y ∧ BoardWord w s ∧ cylinder M n.v d x y) ∨
  ∃ t z, IU4102.val f t z ∧ BoardWord w t ∧ IU4102.row D j.v t ∧
    ∀ i, M.mem i n.v → read M z i = read M x i

theorem board_alternative_code (f D : M.obj) {n w j : Γ → N M} {x : Γ → M.obj}
    (dn : Num A n) (dw : Num A w) (dj : Num A j) (dx : V A x) :
    IU823FO.D A (fun a => BoardAlternative f D (n a) (w a) (j a) (x a)) := by
  apply IU823FO.D.or
  · apply IU823FO.D.exN
    apply IU823FO.D.neg
    apply IU823FO.D.ex
    apply IU823FO.D.ex
    let s := (V.last A.up).up
    let y := V.last A.up.up
    exact (val_code' (V.const f) s y).and ((board_word_code dw.up.up.up s).and
      (dCyl dn.up.up.up.v (Num.norm (V.last A)).up.up dx.up.up.up y))
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  let t := (V.last A).up
  let z := V.last A.up
  apply IU823FO.D.and (val_code' (V.const f) t z)
  apply IU823FO.D.and (board_word_code dw.up.up t)
  apply IU823FO.D.and
  · apply IU823FO.D.ex
    exact (val_code' (V.const D) dj.up.up.up.v (V.last A.up.up)).and (t.up.mem (V.last A.up.up))
  apply IU823FO.D.all
  let i := V.last A.up.up
  exact (i.mem dn.up.up.up.v).imp ((z.up.rd i).eq (dx.up.up.up.rd i))

def boardTest (f D : M.obj) (n w j : N M) :=
  cut M (Boards M M.omega) (BoardAlternative f D n w j)

theorem board_test_code (f D : M.obj) {n w j : Γ → N M}
    (dn : Num A n) (dw : Num A w) (dj : Num A j) :
    V A (fun a => boardTest f D (n a) (w a) (j a)) :=
  vCut (V.const _) (board_alternative_code f D dn.up dw.up dj.up (V.last A))

theorem board_test_read (hx : ArrayOn M M.omega x) :
    M.mem x (boardTest f D n w j) ↔ BoardAlternative f D n w j x :=
  (mem_cut _ (board_alternative_code f D (Num.const n) (Num.const w) (Num.const j)
    (V.root M)) x).trans (and_iff_right ((mem_boards _ _).mpr hx))

theorem BoardMap.open_test (map : BoardMap M f) (tests : RealTests M.omega D)
    (n w j : N M) : OpenRel M M.omega M.empty (boardTest f D n w j) := by
  intro x hx hit
  refine ⟨n.v,small_nat n,bounded_nat n,?_⟩
  rcases (board_test_read hx.1).mp hit with ⟨d,miss⟩|⟨s,y,sy,head,⟨U,ju,su⟩,pins⟩
  · refine ⟨d,?_⟩
    intro y hy near
    refine (board_test_read hy.1).mpr (.inl ⟨d,?_⟩)
    rintro ⟨t,z,tz,head,close⟩
    exact miss ⟨t,z,tz,head,fun i h k hk => (near i h k hk).trans (close i h k hk)⟩
  obtain ⟨l,lw,stay⟩ := (IU4103.typed tests ju).2.2.1 _ su
  let k : N M := ⟨l,lw⟩
  obtain ⟨b,keep⟩ := map.openMap _ _ sy (cp (lo w) k)
  refine ⟨b,?_⟩
  intro q hq near
  have xy : cylinder M n.v b y q := by
    intro i hi r hr
    rw [pins i hi]
    exact near i hi r hr
  obtain ⟨z,az,close,exact'⟩ := board_splice (IU4103.typed map.fn sy).2 hq.1 xy
  obtain ⟨t,tz,word⟩ := keep z az close
  exact (board_test_read hq.1).mpr (.inr ⟨t,z,tz,head.kept (board_cut word (cpL _ _)),
    ⟨U,ju,stay t (IU4103.typed map.fn tz).1 (board_cut word (cpR _ _))⟩,exact'⟩)

theorem BoardMap.dense_test (map : BoardMap M f) (tests : RealTests M.omega D)
    (n w j : N M) : DenseRel M M.omega M.empty (boardTest f D n w j) := by
  intro x hx a _ aw d
  by_cases approx : ∃ s y, IU4102.val f s y ∧ BoardWord w s ∧ cylinder M n.v d x y
  · obtain ⟨s,y,sy,head,near⟩ := approx
    obtain ⟨b,keep⟩ := map.continuous _ _ sy n d
    obtain ⟨U,ju⟩ := IU4103.total tests j.ok
    obtain ⟨t,gt,word,tu⟩ := (IU4103.typed tests ju).2.2.2 s (cp (lo w) b).v
      (IU4103.typed map.fn sy).1 (cp (lo w) b).ok
    obtain ⟨z,tz⟩ := IU4103.total map.fn gt
    have yz := keep _ _ tz (board_cut word (cpR _ _))
    have xz : cylinder M n.v d x z := fun i hi r hr =>
      (near i hi r hr).trans (yz i hi r hr)
    obtain ⟨q,aq,close,pins⟩ := board_splice hx.1 (IU4103.typed map.fn tz).2 xz
    exact ⟨q,⟨aq,empty_sub _⟩,fun i hi => close i (aw _ hi),
      (board_test_read aq).mpr (.inr ⟨t,z,tz,head.kept (board_cut word (cpL _ _)),
        ⟨U,ju,tu⟩,fun i hi => (pins i hi).symm⟩)⟩
  exact ⟨x,hx,fun _ _ _ _ => Iff.rfl,(board_test_read hx.1).mpr (.inl ⟨d,approx⟩)⟩

theorem BoardMap.tests (map : BoardMap M f) (tests : RealTests M.omega D) :
    ∃ G, Tests M M.omega M.empty G ∧
      ∀ n w j : N M, read M G (cp n (cp w j)).v = boardTest f D n w j := by
  let k := Num.norm (V.root M)
  obtain ⟨G,g,read'⟩ := map_exists M.omega (board_test_code f D k.lo k.hi.lo k.hi.hi)
  have get (i : N M) : read M G i.v = boardTest f D (lo i) (lo (hi i)) (hi (hi i)) := by
    have e := read' i.v i.ok
    rwa [asN_v] at e
  refine ⟨G,⟨g,?_⟩,?_⟩
  · intro i
    rw [get]
    exact ⟨map.open_test tests _ _ _,map.dense_test tests _ _ _⟩
  intro n w j
  rw [get,lo_cp,hi_cp,lo_cp,hi_cp]

#print axioms BoardMap.open_test
#print axioms BoardMap.dense_test
#print axioms BoardMap.tests
end IU4102.Native
