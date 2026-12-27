import IUActualSurvivalAmbient
import IUActualSurvivalLocal

/-!
# Internal comparison of two relative cuts

A genuine zero-bound satisfaction table fixes the free environment. Removing
the free-variable tags recovers exactly the original finite argument graph.
The class used for moving positions is given by a uniform formula test.
-/

noncomputable section
namespace IU.CardinalFoundation.Survival.Ambient
open FirstOrder FirstOrder.Language Relative Mark Inside
open Relative.Internal (mem_ω)
open Silver (tuple)
universe u

variable {I J : Type} {n : ℕ}

abbrev ClassTest {I : Type} (C : ∀ W : World.{u}, Val I W → ZFSet.{u} → Prop) : Prop :=
  ∀ {J : Type} (ρ : I → J) (i : J), DP (I := J) (fun W v => C W (v ∘ ρ) (v i).val)

namespace World
variable (W : World.{u}) {D : ZFSet.{u}}

theorem argument_mem (hd : D ∈ W.X) (v : Fin n → ↥D) : tuple v ∈ W.X := by
  have eq : tuple v = Relative.Internal.tuple id v := by
    apply ZFSet.ext
    intro z
    rw [tuple,argumentGraph,Relative.Internal.tuple,mem_graph,mem_graph]
    exact ⟨fun ⟨j,h⟩ => ⟨j.down,h⟩,fun ⟨j,h⟩ => ⟨⟨j⟩,h⟩⟩
  rw [eq]
  exact W.tuple_mem hd id W.num v

/-- All pairs of the raw argument graph, including the converse check
against extraneous entries. -/
def untag (g e : ZFSet.{u}) : Prop :=
  ∀ p : W.X, p.val ∈ g ↔ ∃ i y : W.X, p.val = ZFSet.pair i.val y.val ∧
    ZFSet.pair (ZFSet.pair (numeral 0) i.val) y.val ∈ e

theorem untag_iff (hd : D ∈ W.X) (v : Fin n → ↥D) (g : W.X) :
    W.untag g.val (env v (default : Fin 0 → ↥D)) ↔ g.val = tuple v := by
  have ok (p : W.X) : p.val ∈ tuple v ↔ ∃ i y : W.X, p.val = ZFSet.pair i.val y.val ∧
      ZFSet.pair (ZFSet.pair (numeral 0) i.val) y.val ∈ env v (default : Fin 0 → ↥D) := by
    constructor
    · intro h
      obtain ⟨j,hj⟩ := mem_graph.mp h
      exact ⟨⟨_,W.num j.down.val⟩,⟨_,W.tr.mem_trans (v j.down).prop hd⟩,hj.symm,
        mem_graph.mpr ⟨.inl j.down,rfl⟩⟩
    · rintro ⟨i,y,hp,h⟩
      obtain ⟨j,hj,hy⟩ := pair_mem_graph.mp h
      cases j with
      | inr j => exact Fin.elim0 j
      | inl j =>
        have hi : numeral j.val = i.val := (ZFSet.pair_inj.mp hj).2
        rw [hp,← hi,← hy]
        exact mem_graph.mpr ⟨⟨j⟩,rfl⟩
  constructor
  · intro h
    apply ZFSet.ext
    intro p
    constructor
    · intro hp
      let x : W.X := ⟨p,W.tr.mem_trans hp g.prop⟩
      exact (ok x).mpr ((h x).mp hp)
    · intro hp
      let x : W.X := ⟨p,W.tr.mem_trans hp (W.argument_mem hd v)⟩
      exact (h x).mpr ((ok x).mp hp)
  · intro e p
    rw [e]
    exact ok p

theorem test_iff (P D a c g : W.X) :
    (∃ e : W.X, W.untag g.val e.val ∧
      W.holdsFor P.val D.val a.val (numeral 0) c.val e.val) ↔
      Test P.val D.val a.val c.val g.val := by
  constructor
  · rintro ⟨e,he,t⟩
    obtain ⟨m,hm⟩ := mem_ω.mp t.1
    rw [hm] at t
    obtain ⟨φ,v,w,hc,u,ok⟩ := (W.holdsFor_iff P D.prop e.prop).mp t
    rw [Unique.eq_default w] at u ok
    rw [u] at he
    exact ⟨m,φ,v,hm,hc.symm,(W.untag_iff D.prop v g).mp he,ok⟩
  · rintro ⟨m,φ,v,ha,hc,hg,ok⟩
    rw [ha,hc]
    exact ⟨⟨_,W.env_mem D.prop v default⟩,(W.untag_iff D.prop v g).mpr hg,
      (W.holdsFor_row P D.prop φ v default).mpr ok⟩

end World

namespace DP

theorem untag {g e : Fn.{u} I} (hg : DF g) (he : DF e) :
    DP (I := I) (fun W v => W.untag (g W v) (e W v)) := by
  have p := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have i := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have y := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have eq := p.up.up.eq (i.up.pair y)
  have hit := (((DF.num 0).pair i.up).pair y).mem he.up.up.up
  exact ((p.mem hg.up).iff (eq.and hit).ex.ex).all

theorem test (P D n c g : I) :
    DP.{u} (I := I) (fun _ v => Test (v P).val (v D).val (v n).val (v c).val (v g).val) := by
  have t (i : I) := DF.var.{u} (I := I ⊕ Fin 1) (.inl i)
  have e := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have sat := holdsFor (t D) (t n) (DF.num 0) (t c) e (t P)
  exact ((untag (t g) e).and sat).ex.congr fun W v =>
    W.test_iff (v P) (v D) (v n) (v c) (v g)

variable {C : ∀ W : World.{u}, Val I W → ZFSet.{u} → Prop}

theorem paired (ρ : I → J) (D g h : J) (hc : ClassTest C) :
    DP (I := J) (fun W v => Paired W.X (C W (v ∘ ρ)) (v D).val (v g).val (v h).val) := by
  have t (i : Fin 3) := DF.var.{u} (I := J ⊕ Fin 3) (.inr i)
  have d := DF.var.{u} (I := J ⊕ Fin 3) (.inl D)
  have point (i : Fin 3) := hc ((Sum.inl : J → J ⊕ Fin 3) ∘ ρ) (.inr i)
  have fixed := ((t 1).mem d).and ((t 2).eq (t 1))
  have move := ((t 1).mem d).neg.and (((t 2).mem d).neg.and ((point 1).and (point 2)))
  have one := (((t 0).pair (t 1)).mem (DF.var (.inl g))).imp
    ((((t 0).pair (t 2)).mem (DF.var (.inl h))).imp (fixed.or move))
  have s (i : Fin 6) := DF.var.{u} (I := J ⊕ Fin 6) (.inr i)
  have entry (i j : Fin 6) (k : J) := ((s i).pair (s j)).mem (DF.var (.inl k))
  have moving (i : Fin 6) := ((s i).mem (DF.var (.inl D))).neg
  have law := (moving 1).imp
    ((moving 4).imp (((s 1).mem (s 4)).iff ((s 2).mem (s 5))))
  exact one.alls.and ((entry 0 1 g).imp ((entry 0 2 h).imp
    ((entry 3 4 g).imp ((entry 3 5 h).imp law)))).alls

theorem compare (P D E : I) (h : ClassTest C) :
    DP (I := I) (fun W v => Compare W.X (C W v) (v P).val (v D).val (v E).val) := by
  let ρ : I → I ⊕ Fin 4 := Sum.inl
  have i := DF.var.{u} (I := (I ⊕ Fin 4) ⊕ Fin 1) (.inr 0)
  have x := DF.var.{u} (I := ((I ⊕ Fin 4) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have g := DF.var.{u} (I := I ⊕ Fin 4) (.inr 2)
  have d := DF.var.{u} (I := I ⊕ Fin 4) (ρ D)
  have within := (((i.up.pair x).mem g.up.up).imp (x.mem d.up.up)).all.all
  have read (a : I) (j : Fin 4) := test.{u} (ρ P) (ρ a) (.inr 0) (.inr 1) (.inr j)
  have guard (j : Fin 4) := (test.{u} (I := (I ⊕ Fin 4) ⊕ Fin 1)
    (.inl (ρ P)) (.inl (ρ E)) (.inl (.inr 0)) (.inr 0) (.inl (.inr j))).ex
  have pair := paired ρ (ρ D) (.inr 2) (.inr 3) h
  have fixed := within.imp ((read E 2).iff (read D 2))
  have tail := (guard 2).imp ((guard 3).imp (pair.imp ((read E 2).iff (read E 3))))
  exact (fixed.and tail).alls

end DP

end IU.CardinalFoundation.Survival.Ambient
