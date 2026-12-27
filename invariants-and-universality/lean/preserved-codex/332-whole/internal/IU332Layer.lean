import IU332Rank
open IU16410 IU823FO IU311Internal
noncomputable section
namespace IU332AD
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

/-- Countable transitive witness containing the root, using internal omega. -/
def HC (M : Model.{u}) (x : M.obj) := ∃ T j, M.isTrans T ∧ M.mem x T ∧ Emb M T M.omega j
def Anc (M : Model.{u}) (x z : M.obj) := ∀ T, M.isTrans T → M.mem x T → M.mem z T
def layer (M : Model.{u}) (x i z : M.obj) := Anc M x z ∧ rk M z = i
def Incl (M : Model.{u}) (x y i : M.obj) := ∀ z, layer M x i z → layer M y i z
def Diff (M : Model.{u}) (x y i : M.obj) := ¬ (Incl M x y i ∧ Incl M y x i)
def First (M : Model.{u}) (x y i : M.obj) :=
  M.Ordinal i ∧ Diff M x y i ∧ ∀ j, M.mem j i → ¬ Diff M x y j
def first (M : Model.{u}) (x y : M.obj) := pick M.empty (First M x y)
def Edge (M : Model.{u}) (h x y : M.obj) :=
  let a := read M h x
  let b := read M h y
  x ≠ y ∧ (Incl M a b (first M a b) ∨ Incl M b a (first M a b))

variable {Γ : Type u} {A : Ctx M Γ} {a b c : Γ → M.obj}
theorem dAnc (ha : V A a) (hb : V A b) : D A fun t => Anc M (a t) (b t) := by
  unfold Anc
  adfo
theorem dLayer (ha : V A a) (hb : V A b) (hc : V A c) :
    D A fun t => layer M (a t) (b t) (c t) := (dAnc ha hc).and ((vrk hc).eq hb)
theorem dIncl (ha : V A a) (hb : V A b) (hc : V A c) :
    D A fun t => Incl M (a t) (b t) (c t) := by
  unfold Incl
  repeat' first | with_reducible apply dLayer | adstep
theorem dDiff (ha : V A a) (hb : V A b) (hc : V A c) :
    D A fun t => Diff M (a t) (b t) (c t) :=
  ((dIncl ha hb hc).and (dIncl hb ha hc)).neg
theorem vFirst (ha : V A a) (hb : V A b) :
    V A fun t => first M (a t) (b t) := by
  unfold first
  apply V.pick (V.const _)
  unfold First
  repeat' first | with_reducible apply dDiff | adstep
theorem dEdge (ha : V A a) (hb : V A b) (hc : V A c) :
    D A fun t => Edge M (a t) (b t) (c t) := by
  unfold Edge
  repeat' first | with_reducible apply dIncl | with_reducible apply vFirst | adstep

macro "layerstep" : tactic => `(tactic| first
  | with_reducible apply dEdge | with_reducible apply dLayer | with_reducible apply dAnc
  | with_reducible apply vFirst | with_reducible apply vrk | adstep)
macro "layerfo" : tactic => `(tactic| repeat' layerstep)
variable {x y z i j : M.obj}
theorem selfAnc (x : M.obj) : Anc M x x := fun _ _ h => h
theorem Anc.child (hz : Anc M x z) (h : M.mem y z) : Anc M x y :=
  fun T tr tx => tr _ (hz T tr tx) _ h
theorem Anc.good (hz : Anc M x z) (hx : HC M x) : Good M z := by
  obtain ⟨T,_,tr,m,_⟩ := hx
  exact ranked tr (hz T tr m)
theorem Anc.below (hz : Anc M x z) (hx : HC M x) (d : z ≠ x) :
    M.mem (rk M z) (rk M x) := by
  obtain ⟨T,_,tr,m,_⟩ := hx
  obtain ⟨B,b⟩ := sep (p:=fun v => v = x ∨ M.mem (rk M v) (rk M x)) T (by layerfo)
  have tb : M.isTrans B := by
    intro v hv w hw
    obtain ⟨vt,ev⟩ := (b _).mp hv
    refine (b w).mpr ⟨tr v vt _ hw,.inr ?_⟩
    have l := rank_lt (ranked tr vt) hw
    exact ev.elim (fun e => e ▸ l) fun k => (law (ranked tr m)).1.1 _ k _ l
  exact ((b z).mp (hz B tb ((b _).mpr ⟨m,.inl rfl⟩))).2.resolve_left d

theorem first_unique (u : First M x y i) (v : First M x y j) : i = j :=
  (internal_ord_compare u.1 v.1).elim id fun k => k.elim
    (fun a => (v.2.2 _ a u.2.1).elim) fun a => (u.2.2 _ a v.2.1).elim
theorem first_spec (hx : HC M x) (hy : HC M y) (d : x ≠ y) :
    First M x y (first M x y) := by
  have ax := (law ((selfAnc x).good hx)).1
  have ay := (law ((selfAnc y).good hy)).1
  have exist : ∃ k, M.Ordinal k ∧ Diff M x y k := by
    by_cases h : Anc M y x
    · refine ⟨_,ay,fun u => ?_⟩
      have p := (u.2 y ⟨selfAnc y,rfl⟩).1.below hx (Ne.symm d)
      exact no_self M _ (ay.1 _ (h.below hy d) _ p)
    · exact ⟨_,ax,fun u => h (u.1 x ⟨selfAnc x,rfl⟩).1⟩
  obtain ⟨k,ok,diff⟩ := exist
  have os := ordinal_succ ok
  obtain ⟨v,hv,p,min⟩ := minimal (M.succ k) (dDiff (V.const x) (V.const y) (V.root _))
    ⟨k,(in_succ_ordinal _ _ _).mpr (.inr rfl),diff⟩
  have r : First M x y v := ⟨mem_is_ordinal os hv,p,fun w hw => min _ hw (os.1 v hv _ hw)⟩
  have e : first M x y = v := pick_spec r fun _ f => first_unique f r
  rw [e]
  exact r

theorem First.prev (f : First M x y i) (lt : M.mem j i) :
    Incl M x y j ∧ Incl M y x j := byContradiction (f.2.2 j lt)
theorem First.symm (f : First M x y i) : First M y x i :=
  ⟨f.1,fun h => f.2.1 h.symm,fun _ l d => d (f.prev l).symm⟩
theorem First.triangle (f : First M x y i) (g : First M x z j) (k : First M y z j) :
    ¬ M.mem i j := fun lt => f.2.1
  ⟨fun w hw => (k.prev lt).2 w ((g.prev lt).1 _ hw),
   fun w hw => (g.prev lt).2 w ((k.prev lt).1 _ hw)⟩

end IU332AD
