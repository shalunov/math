import IU4101PhysicalTopology
import IU4101Reflect

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift Classical
open InvariantsUniversality.Chapter6.InternalJ IU4101RawPayload IU4101DenseMixed IU4101PhysicalTopology
noncomputable section
namespace IU4101TargetRows
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 8500000
set_option maxRecDepth 7800

local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def chartCell (Y f : M.obj) (w : N M) :=
  pick M.empty (fun U => ∀ x, M.mem x U ↔
    M.mem x Y ∧ Fits (view M (read M f x)) w)

theorem chartCell_spec (Y f : M.obj) (w : N M) (x : M.obj) :
    M.mem x (chartCell Y f w) ↔ M.mem x Y ∧ Fits (view M (read M f x)) w := by
  obtain ⟨U,h⟩ := sep Y (IU4101Cantor.fits_def (RV.view ((V.const f).rd (V.root M))) (Num.const w))
  have e : chartCell Y f w = U := pick_spec h (fun Z hZ => M.ext _ _ fun x => (hZ x).trans (h x).symm)
  rw [e,h]

theorem chartCell_code (Y f : M.obj) {w : Γ → N M} (dw : Num A w) :
    V A (fun a => chartCell Y f (w a)) := by
  apply V.pick (r:=fun a U => ∀ x, M.mem x U ↔
    M.mem x Y ∧ Fits (view M (read M f x)) (w a)) (V.const M.empty)
  apply D.all
  let x := V.last A.up
  exact (x.mem (V.last A).up).iff ((x.mem (V.const Y)).and
    (IU4101Cantor.fits_def (RV.view ((V.const f).rd x)) dw.up.up))

/-- Chart topology via its very basis, not any arbitrary prior
    list of separating tests. The coded basis graph is internal. -/
theorem charted_basis {Y G f : M.obj}
    (g : IU4102.graph f (IU4102.el Y) (IU4102.el G)) (real : M.sub G (cantor M))
    (onto : ∀ z, M.mem z G → ∃ x, IU4102.val f x z)
    (inj : ∀ x y z, IU4102.val f x z → IU4102.val f y z → x = y) :
    ∃ B, IU4101.Basic M.omega Y B ∧ Chart Y B G f ∧
      ∀ w : N M, ∀ x, IU4102.row B w.v x ↔ M.mem x Y ∧ Fits (view M (read M f x)) w := by
  obtain ⟨B,b,e⟩ := graph_exact M.omega (P:=fun U => IU4102.sub U Y)
    (chartCell_code Y f (Num.norm (V.root M)))
    (fun i _ x h => ((chartCell_spec Y f (asN M i) x).mp h).1)
  have r (w : N M) (x : M.obj) :
      IU4102.row B w.v x ↔ M.mem x Y ∧ Fits (view M (read M f x)) w := by
    unfold IU4102.row
    simp only [e,w.ok,true_and,asN_v,exists_eq_left]
    exact chartCell_spec Y f w x
  have rd {x : M.obj} {p : Real M} (a : IU4102.val f x p.v) :
      view M (read M f x) = p := (congrArg (view M) (read_old g a)).trans (view_eq p)
  refine ⟨B,⟨b,?_,?_⟩,⟨g,onto,inj,real,?_,?_⟩,r⟩
  · intro x hx
    let w := tab (0 : N M) (fun _ => 0)
    exact ⟨w.v,w.ok,(r w x).mpr ⟨hx,fun i h => (lt0 i (by simpa [w] using h)).elim⟩⟩
  · intro x y hx hy eq
    have p := legal_read_old g hx
    have q := legal_read_old g hy
    let rx : Real M := ⟨_,(M.power_spec _ _).mp (real _ (IU4103.typed g p).2)⟩
    let ry : Real M := ⟨_,(M.power_spec _ _).mp (real _ (IU4103.typed g q).2)⟩
    have bit_eq (i : N M) : bit rx i = bit ry i := by
      let w := tab (S i) (bit rx)
      have a : Fits rx w := by
        intro j h
        change j < lo (tab (S i) (bit rx)) at h
        rw [lo_tab] at h
        rw [look_tab (bitIn rx) h,bit_bool]
      have u : IU4102.row B w.v x := (r w x).mpr ⟨hx,(rd (p:=rx) p).symm ▸ a⟩
      have v : Fits ry w := rd (p:=ry) q ▸ ((r w y).mp ((eq _ w.ok).mp u)).2
      have h : i < lo w := by rw [lo_tab]; exact next _
      exact (a i h).trans (v i h).symm
    have eq : read M f x = read M f y := congrArg Real.v (Real.by_bit bit_eq)
    exact inj x y _ p (by rwa [eq])
  · intro x p w xp pw
    refine ⟨w,(r _ _).mpr ⟨(IU4103.typed g xp).1,(rd xp).symm ▸ pw⟩,fun y q yq h => ?_⟩
    exact rd yq ▸ ((r w y).mp h).2
  · intro x p i xp xi
    have p' := (r i x).mp xi
    refine ⟨i,rd xp ▸ p'.2,fun y q yq h => ?_⟩
    exact (r i y).mpr ⟨(IU4103.typed g yq).1,(rd yq).symm ▸ h⟩

private theorem empty_succ (M : Model.{u}) :
    IU4102.succ M.empty (1 : N M).v :=
  fun x => IU633FO.succMem (M:=M) (i:=(0 : N M)) (x:=x)

theorem zeroRow (M : Model.{u}) {a L C E Q : M.obj}
    (tw : IU4102.tower M.omega a L C E Q) (h : IU4102.le M.empty a) (x : M.obj) :
    IU4102.row C M.empty x ↔
      IU4102.graph x (IU4102.el M.omega) IU4102.Native.Bits := by
  rw [(tw.2.2.2 M.empty h).1 x]
  constructor
  · rintro (⟨_,g⟩|⟨j,s,_⟩|⟨l,_⟩)
    · exact g
    · exact (M.empty_spec _ ((s j).mpr (.inr rfl))).elim
    · exact (l.1 M.empty_spec).elim
  · exact fun g => .inl ⟨M.empty_spec,g⟩

theorem oneRow (M : Model.{u}) (HZ : IU4102.ZF M.obj) {a L C E Q : M.obj}
    (tw : IU4102.tower M.omega a L C E Q) (h : IU4102.le (1 : N M).v a) (x : M.obj) :
    IU4102.row C (1 : N M).v x ↔
      IU4102.graph x (IU4102.el M.omega) (IU4102.row C M.empty) := by
  rw [(tw.2.2.2 _ h).1 x]
  constructor
  · rintro (⟨z,_⟩|⟨j,s,g⟩|⟨l,_⟩)
    · exact (z _ (((empty_succ M) _).mpr (.inr rfl))).elim
    · exact (IU4101.succUniq HZ s (empty_succ M)) ▸ g
    · exact (l.2 ⟨_,empty_succ M⟩).elim
  · exact fun g => .inr (.inl ⟨_,empty_succ M,g⟩)

def flatten (x : M.obj) := tape (fun j => val M (read M x (lo j).v) (hi j))

theorem flatten_code {x : Γ → M.obj} (dx : V A x) : RV A (fun t => flatten (x t)) := by
  apply FnV.tape
  let j := Num.norm (V.last A)
  exact (FnV.rd (dx.up.rd j.lo.v)).call j.hi

private theorem flatten_inside (x : M.obj) :
    Inside (fun j => val M (read M x (lo j).v) (hi j)) := by
  let j := Num.norm (V.root M)
  exact graph_exists ((FnV.rd ((V.const x).rd j.lo.v)).call j.hi)

def rebuildEntry (x : Real M) (i : N M) := graphOf (fun j => bit x (cp i j))

private theorem entry_inside (x : Real M) (i : N M) :
    Inside (fun j => bit x (cp i j)) :=
  graph_exists ((RV.const x).bit.call ((Num.const i).cp (Num.norm (V.root M))))

theorem entry_code {x : Γ → Real M} (dx : RV A x) {i : Γ → N M} (di : Num A i) :
    V A (fun t => rebuildEntry (x t) (i t)) :=
  (show FnV A (fun t j => bit (x t) (cp (i t) j)) from
    dx.up.bit.call (di.up.cp (Num.norm (V.last A)))).graph

def rebuildRow (x : Real M) := graphSet M.omega (fun i => rebuildEntry x (asN M i))

theorem rebuildRow_code {x : Γ → Real M} (dx : RV A x) : V A (fun t => rebuildRow (x t)) :=
  graphSet_code (V.const M.omega) (entry_code dx.up (Num.norm (V.last A)))

private theorem entry_bits (x : Real M) (i : N M) :
    IU4102.graph (rebuildEntry x i) (IU4102.el M.omega) IU4102.Native.Bits := by
  let h := (entry_inside x i).graph
  have g := (numeric_play_iff (rebuildEntry x i)).mpr (h.fun_eq.symm ▸ h)
  refine ⟨?_,g.2⟩
  intro p hp
  obtain ⟨j,rfl⟩ := (h p).mp hp
  refine ⟨j.v,(bit x (cp i j)).v,j.ok,?_,(pair_iff _ _ _).mpr rfl⟩
  unfold bit
  split
  · exact .inr ⟨M.empty,M.empty_spec,empty_succ M⟩
  · exact .inl M.empty_spec

theorem rebuildRow_graph (x : Real M) {C : M.obj}
    (c₀ : ∀ y, IU4102.row C M.empty y ↔ IU4102.graph y (IU4102.el M.omega) IU4102.Native.Bits) :
    IU4102.graph (rebuildRow x) (IU4102.el M.omega) (IU4102.row C M.empty) ∧
      ∀ i : N M, ∀ y, IU4102.val (rebuildRow x) i.v y ↔ y = rebuildEntry x i := by
  obtain ⟨g,e⟩ := built_graph M.omega (entry_code (RV.const x) (Num.norm (V.root M)))
    (fun i _ => (c₀ _).mpr (entry_bits x (asN M i)))
  exact ⟨g,fun i y => by unfold rebuildRow; rw [e,asN_v,and_iff_right i.ok]⟩

theorem flatten_rebuild (x : Real M) : flatten (rebuildRow x) = x := by
  obtain ⟨g,e⟩ := built_graph M.omega (P:=fun _ => True)
    (entry_code (RV.const x) (Num.norm (V.root M))) (fun _ _ => trivial)
  apply Real.by_bit
  intro n
  obtain ⟨i,j,rfl⟩ := pairing_onto n
  have ed : IU4102.val (rebuildRow x) i.v (rebuildEntry x i) := by
    unfold rebuildRow; rw [e,asN_v]; exact ⟨i.ok,rfl⟩
  unfold flatten
  have v : read M (rebuildRow x) i.v = rebuildEntry x i := read_old g ed
  rw [(flatten_inside _).bit_tape,lo_cp,hi_cp,v]
  unfold rebuildEntry
  rw [(entry_inside x i).graph.fun_eq,bit_bool]


theorem old_graph_eq_read (HZ : IU4102.ZF M.obj) {P Q R : M.obj → Prop} {f g : M.obj}
    (gf : IU4102.graph f P Q) (gg : IU4102.graph g P R)
    (eq : ∀ x, P x → read M f x = read M g x) : f = g := by
  apply IU4102.Native.graphValUnique HZ gf gg
  intro x y
  constructor
  · intro v
    have hx := (IU4103.typed gf v).1
    have h := legal_read_old gg hx
    rwa [←eq _ hx,read_old gf v] at h
  · intro v
    have hx := (IU4103.typed gg v).1
    have h := legal_read_old gf hx
    rwa [eq _ hx,read_old gg v] at h

private theorem zero_digit_id (HZ : IU4102.ZF M.obj) {y : M.obj}
    (g : IU4102.graph y (IU4102.el M.omega) IU4102.Native.Bits) (j : N M) :
    IU823FO.bool (val M y j) = val M y j := by
  have v := legal_read_old g j.ok
  have b := (IU4103.typed g v).2
  change IU4102.Native.Bits (read M y j.v) at b
  rcases b with z|⟨t,tz,s⟩
  · have e := IU4103.emptyEq HZ z M.empty_spec
    unfold val
    rw [e,show asN M M.empty = (0 : N M) from asN_v 0]
    simp [IU823FO.bool]
  · have e := IU4103.emptyEq HZ tz M.empty_spec
    subst t
    have e' := M.ext _ _ (fun k => (s k).trans ((empty_succ M) k).symm)
    unfold val
    rw [e',asN_v]
    simp [IU823FO.bool,nz]

theorem rebuild_flatten (HZ : IU4102.ZF M.obj) {C x : M.obj}
    (c₀ : ∀ y, IU4102.row C M.empty y ↔ IU4102.graph y (IU4102.el M.omega) IU4102.Native.Bits)
    (g : IU4102.graph x (IU4102.el M.omega) (IU4102.row C M.empty)) :
    rebuildRow (flatten x) = x := by
  let b := flatten x
  obtain ⟨gg,v⟩ := rebuildRow_graph b c₀
  apply old_graph_eq_read HZ gg g
  intro i hi
  let k : N M := ⟨i,hi⟩
  have ek := read_old gg ((v k _).mpr rfl)
  change read M (rebuildRow b) k.v = read M x k.v
  rw [ek]
  let y := read M x k.v
  have gy := (c₀ y).mp (IU4103.typed g (legal_read_old g hi)).2
  apply old_graph_eq_read HZ (entry_bits b k) gy
  intro j hj
  let n : N M := ⟨j,hj⟩
  have a : bit b (cp k n) = val M y n := by
    change bit (flatten x) (cp k n) = val M (read M x k.v) n
    unfold flatten
    rw [(flatten_inside _).bit_tape,lo_cp,hi_cp,zero_digit_id HZ gy]
  have b' : val M (rebuildEntry b k) n = bit b (cp k n) := (entry_inside b k).graph.val_eq n
  have eqn : val M (rebuildEntry b k) n = val M y n := b'.trans a
  have hn {v : M.obj} (hv : IU4102.Native.Bits v) : M.mem v M.omega := by
    rcases hv with z|⟨t,tz,s⟩
    · rw [IU4103.emptyEq HZ z M.empty_spec]; exact (0 : N M).ok
    · have e := IU4103.emptyEq HZ tz M.empty_spec
      subst t
      rw [M.ext _ _ (fun k => (s k).trans ((empty_succ M) k).symm)]
      exact (1 : N M).ok
  have er := hn ((IU4103.typed (entry_bits b k) (legal_read_old (entry_bits b k) hj)).2)
  have ey := hn ((IU4103.typed gy (legal_read_old gy hj)).2)
  unfold val at eqn
  exact ((congrArg N.v (asN_v (⟨_,er⟩ : N M))).symm.trans (congrArg N.v eqn)).trans
    (congrArg N.v (asN_v (⟨_,ey⟩ : N M)))

/-- First positive target row from the literal tower, not a copy of
    raw X. It is the actual model countable product of zero-bit graphs. -/
theorem actual_row_one_chart (M : Model.{u}) (HZ : IU4102.ZF M.obj) {a L C E Q : M.obj}
    (tw : IU4102.tower M.omega a L C E Q) (h₀ : IU4102.le M.empty a)
    (h₁ : IU4102.le (1 : N M).v a) :
    ∃ Y T f, (∀ y, M.mem y Y ↔ IU4102.row C (1 : N M).v y) ∧
      IU4101.Basic M.omega Y T ∧ Chart Y T (cantor M) f := by
  obtain ⟨Y,yr⟩ := IU4101.rowSet tw.1 h₁
  obtain ⟨f,g,e⟩ := graph_exact Y (P:=IU4102.el (cantor M)) (flatten_code (V.root M)).v
    (fun x _ => (M.power_spec _ _).mpr (flatten x).sub)
  have cc := zeroRow M tw h₀
  have o : ∀ z, M.mem z (cantor M) → ∃ x, IU4102.val f x z := by
    intro z hz
    let b : Real M := ⟨z,(M.power_spec _ _).mp hz⟩
    exact ⟨rebuildRow b,(e _ _).mpr ⟨(yr _).mpr ((oneRow M HZ tw h₁ _).mpr
      (rebuildRow_graph b cc).1),congrArg Real.v (flatten_rebuild b).symm⟩⟩
  have one : ∀ x y z, IU4102.val f x z → IU4102.val f y z → x = y := by
    intro x y z xz yz
    obtain ⟨hx,ex⟩ := (e x z).mp xz
    obtain ⟨hy,ey⟩ := (e y z).mp yz
    have k : flatten x = flatten y := Real.ext (ex.symm.trans ey)
    exact (rebuild_flatten HZ cc ((oneRow M HZ tw h₁ _).mp ((yr _).mp hx))).symm.trans
      ((congrArg rebuildRow k).trans (rebuild_flatten HZ cc ((oneRow M HZ tw h₁ _).mp ((yr _).mp hy))))
  obtain ⟨T,hT,ch,_⟩ := charted_basis g (fun _ h => h) o one
  exact ⟨Y,T,f,yr,hT,ch⟩

/-- Actual local §4101 selector end-to-end at the first positive target
    rank, on the original physical source and literal C[1] row. -/
theorem actual_local_selects_one (M : Model.{u}) (HZ : IU4102.ZF M.obj)
    (hw : IU4102.omega M.omega) (ad : IU4102.AD M.omega) {a X L C E Q : M.obj}
    (oa : IU4102.ord a) (na : ¬ IU4102.void a)
    (cnt : IU4102.emb (IU4102.el a) (IU4102.el M.omega))
    (raw : ∀ D, M.mem D X ↔ IU4102.Native.RawAddressData M.omega a D)
    (tw : IU4102.tower M.omega a L C E Q) (h₀ : IU4102.le M.empty a)
    (h₁ : IU4102.le (1 : N M).v a) :
    ∃ B Y T, IU4101.Basic M.omega X B ∧
      (∀ y, M.mem y Y ↔ IU4102.row C (1 : N M).v y) ∧ IU4101.Basic M.omega Y T ∧
      ∀ R, IU4101.FullRelation X C (1 : N M).v R → IU4101.Selects M.omega X B C (1 : N M).v T R := by
  obtain ⟨P,C',B,G,f,_,xp,r,src,dense⟩ := chart_of_physical_carrier M HZ hw ad oa na cnt raw
  obtain ⟨Y,T,g,yr,bt,dst⟩ := actual_row_one_chart M HZ tw h₀ h₁
  have ba : IU4101.Basic M.omega X B := xp ▸ r.basic
  exact ⟨B,Y,T,ba,yr,bt,fun R h => selects_of_charts ad ba src dense dst yr h⟩


end IU4101TargetRows
