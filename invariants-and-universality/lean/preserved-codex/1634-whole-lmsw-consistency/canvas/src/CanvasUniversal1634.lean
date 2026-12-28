import CanvasInterpret1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
namespace System
variable {g : System V}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
variable {w : V.obj} {u : Generic g.full G} {f : u.Domain}

def Binary (V : ZFCModel.{0}) :=
  ∃ H, ∀ R, ∃ L, V.Map L V.omegaTwo V.omegaTwo ∧
    ∀ x y, V.mem x V.omegaTwo → V.mem y V.omegaTwo →
      (V.atPair R x y ↔ V.atPair H (V.app L x) (V.app L y))

theorem ink_bits (u : Generic g.full G) (h : o ∈ G) (hp : g.full.valid p) :
    let E := model _ _ _ (g.axioms u h)
    ink E (inc u o p) = inc u o (ink V p) ∧ bits E (inc u o p) = inc u o (bits V p) := by
  let E := model _ _ _ (g.axioms u h)
  have j (x y) : inc u o (V.ordered x y) = E.ordered (inc u o x) (inc u o y) :=
    inc_ordered (g.coded _) u h x y
  change ink E _ = _ ∧ bits E _ = _
  rw [hp.1.1]
  simp only [tile,ink,bits,j,π₀_pair,π₁_pair]
  erw [π₁_pair E,π₀_pair E]
  exact ⟨rfl,rfl⟩

theorem pick_tags (u : Generic g.full G) (h : o ∈ G) (a : g.Page u o f i) :
    let E := model _ _ _ (g.axioms u h)
    ∃ L, E.Map L E.omegaTwo E.omegaTwo ∧
      ∀ x, V.mem x V.omegaTwo → ∃ z, E.app L (inc u o x) = inc u o z ∧
        g.Tag i x z ∧ shown V G i z := by
  let c := g.coded V.omegaTwo
  let E := model c u o (g.axioms u h)
  obtain ⟨H,b,_,_⟩ := (world c u h).interpretation
  obtain ⟨A,m⟩ := V.defineRel V.omegaTwo V.omegaTwo (g.Tag i)
    ((DP.eq ((DF.const _ _).ev (DF.here _)) (DF.here _).up).both
      (g.earlyDP i (DF.here _).up (DF.here _)))
  let R := fun x z => E.atPair (inc u o A) x z ∧ ∃ p, E.mem p (u.name H) ∧
    E.atPair (ink E p) (inc u o i) z
  obtain ⟨Q,v⟩ := E.defineRel E.omegaTwo E.omegaTwo R (by
    apply DP.both
    · slots1634
    apply DP.some
    apply DP.both
    · slots1634
    exact DP.atPair (inkDF E (DF.here _)) (DF.const _ _) (DF.here _).up)
  have r (x z) (hx : V.mem x V.omegaTwo) (hz : V.mem z V.omegaTwo) :
      R (inc u o x) (inc u o z) ↔ g.Tag i x z ∧ shown V G i z := by
    apply and_congr ((inc_entry c u h _ _ _).trans (m.2 _ _ hx hz))
    constructor
    · rintro ⟨t,ht,d⟩
      obtain ⟨p,hp,rfl⟩ := (b u _).mp ht
      erw [(ink_bits u h (u.valid _ hp)).1] at d
      exact ⟨_,hp,(inc_entry c u h _ _ _).mp d⟩
    rintro ⟨p,hp,d⟩
    refine ⟨_,(b u _).mpr ⟨p,hp,rfl⟩,?_⟩
    erw [(ink_bits u h (u.valid _ hp)).1]
    exact (inc_entry c u h _ _ _).mpr d
  obtain ⟨L,l,k⟩ := select v (by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := (inc_members u h V.omegaTwo _).mp hx
    obtain ⟨z,hz,b⟩ := a.total hj
    exact ⟨inc u o z,(inc_mem c u h _ _).mpr hz,(r _ _ hj hz).mpr b⟩)
  refine ⟨L,l,?_⟩
  intro x hx
  have j : E.mem (inc u o x) E.omegaTwo := (inc_mem c u h _ _).mpr hx
  obtain ⟨z,hz,e⟩ := (inc_members u h V.omegaTwo _).mp (l.2 _ j).1
  exact ⟨_,e.symm,(r _ _ hx hz).mp (e.symm ▸ k _ j)⟩

theorem universal (u : Generic g.full G) (h : o ∈ G) :
    Binary (model _ _ _ (g.axioms u h)) := by
  let c := g.coded V.omegaTwo
  let E := model c u o (g.axioms u h)
  obtain ⟨H,b,_,_⟩ := (world c u h).interpretation
  obtain ⟨D,v⟩ := E.defineRel E.omegaTwo E.omegaTwo
    (fun x y => ∃ p, E.mem p (u.name H) ∧ E.atPair (bits E p) x y) (by
      apply DP.some
      apply DP.both
      · slots1634
      exact DP.atPair (bitsDF E (DF.here _)) (DF.here _).up.up (DF.here _).up)
  have read (z w) (hz : E.mem (inc u o z) E.omegaTwo) (hw : E.mem (inc u o w) E.omegaTwo) :
      E.atPair D (inc u o z) (inc u o w) ↔ edge V G z w := by
    rw [v.2 _ _ hz hw]
    constructor
    · rintro ⟨t,ht,d⟩
      obtain ⟨p,hp,rfl⟩ := (b u _).mp ht
      erw [(ink_bits u h (u.valid _ hp)).2] at d
      exact ⟨_,hp,(inc_entry c u h _ _ _).mp d⟩
    rintro ⟨p,hp,d⟩
    refine ⟨_,(b u _).mpr ⟨p,hp,rfl⟩,?_⟩
    erw [(ink_bits u h (u.valid _ hp)).2]
    exact (inc_entry c u h _ _ _).mpr d
  refine ⟨D,?_⟩
  intro R
  obtain ⟨i,a⟩ := page u h R
  obtain ⟨L,m,t⟩ := pick_tags u h a
  refine ⟨L,m,?_⟩
  intro x y hx hy
  have lx := (m.2 _ hx).1
  have ly := (m.2 _ hy).1
  obtain ⟨x,hx',rfl⟩ := (inc_members u h V.omegaTwo _).mp hx
  obtain ⟨y,hy',rfl⟩ := (inc_members u h V.omegaTwo _).mp hy
  obtain ⟨z,e,tz,sz⟩ := t _ hx'
  obtain ⟨w,d,tw,sw⟩ := t _ hy'
  erw [e] at lx ⊢
  erw [d] at ly ⊢
  exact ((read _ _ lx ly).trans (a.compare hx' hy' tz tw sz sw)).symm
end System
end Canvas
end
end IU1634.Native
