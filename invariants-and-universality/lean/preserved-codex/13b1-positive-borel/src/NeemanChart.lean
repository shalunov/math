import NeemanCommon
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q X Y κ L Λ E V σ : M.obj}

private def ChartIn (M : ZFCModel.{0}) (X κ L Λ E V : M.obj) :=
  ∀ p, M.mem p X → (M.mem p V ↔ ∃ f, M.mem f X ∧ ∃ a, M.mem a X ∧ M.mem a Λ ∧
    OrderedIn M X p f a ∧ ∃ D, M.mem D X ∧ (∀ i, M.mem i X → M.mem i D → M.mem i κ) ∧
      MapInRank M X D L f ∧ ∃ B, M.mem B X ∧ graphIn M X E D B ∧ M.mem a B)

private theorem chart_test (M : ZFCModel.{0}) :
    Adm M (fun X v => ChartIn M X (v 2) (v 1) (v 4) (v 5) (v 6)) := by
  have u := ((graphIn_adm_wide M 10 5 0 9 (by decide) (by decide) (by decide)).and
    (member M 8 9)).some 9
  have m := ((((member M 10 0).imp (member M 10 2)).all 10).and ((mapInRank_adm M).and u)).some 0
  have v := ((member M 8 4).and ((ordered_test M 7 3 8 (by decide) (by decide)
    (by decide)).and m)).some 8
  exact ((member M 7 6).iff (v.some 3)).all 7

private theorem chart_iff (h : FiniteCore M X) (lx : M.mem L X) (ax : M.mem Λ X)
    (ex : M.mem E X) (vx : M.mem V X) :
    ChartIn M X κ L Λ E V ↔ LowTerms M X κ L Λ E V := by
  have get p (r : ShortRepresentative M κ L X E Λ p) : M.mem p X := by
    obtain ⟨_,_,_,_,u,v,_,_,_,rfl⟩ := r
    exact h.ordered u (h.trans _ ax _ v)
  constructor
  · intro c p
    constructor
    · intro pv
      have px := h.trans _ vx _ pv
      obtain ⟨f,fx,a,aa,al,o,D,dx,d,m,B,bx,g,u⟩ := (c _ px).mp pv
      exact ⟨f,a,D,B,fx,al,⟨fun _ i => d _ (h.trans _ dx _ i) i,
        LevyGraph.of_map ((mapInRank_iff h.trans dx lx fx).mp m)⟩,
        (graphIn_iff h.trans ex dx bx).mp g,u,(ordered_in_iff h.trans px fx aa).mp o⟩
    intro r
    have px := get p r
    apply (c p px).mpr
    obtain ⟨f,a,D,B,fx,al,d,g,u,rfl⟩ := r
    have aa := h.trans _ ax _ al
    have dx := key_mem h.trans ex g
    have bx := edge_mem h.trans ex g
    exact ⟨f,fx,a,aa,al,(ordered_in_iff h.trans px fx aa).mpr rfl,D,dx,
      fun _ _ => d.1 _,(mapInRank_iff h.trans dx lx fx).mpr d.2.map,B,bx,
      (graphIn_iff h.trans ex dx bx).mpr g,u⟩
  intro w p px
  rw [w]
  constructor
  · rintro ⟨f,a,D,B,fx,al,d,g,u,rfl⟩
    have aa := h.trans _ ax _ al
    have dx := key_mem h.trans ex g
    have bx := edge_mem h.trans ex g
    exact ⟨f,fx,a,aa,al,(ordered_in_iff h.trans px fx aa).mpr rfl,D,dx,
      fun _ _ => d.1 _,(mapInRank_iff h.trans dx lx fx).mpr d.2.map,B,bx,
      (graphIn_iff h.trans ex dx bx).mpr g,u⟩
  rintro ⟨f,fx,a,aa,al,o,D,dx,d,m,B,bx,g,u⟩
  exact ⟨f,a,D,B,fx,al,⟨fun _ i => d _ (h.trans _ dx _ i) i,
    LevyGraph.of_map ((mapInRank_iff h.trans dx lx fx).mp m)⟩,
    (graphIn_iff h.trans ex dx bx).mp g,u,(ordered_in_iff h.trans px fx aa).mp o⟩

theorem image_chart (el : Elementary M Y X σ) (h : FiniteCore M Y) (tx : M.isTrans X)
    (ky : M.mem κ Y) (ly : M.mem L Y) (ay : M.mem Λ Y) (ey : M.mem E Y) (vy : M.mem V Y)
    (w : LowTerms M Y κ L Λ E V) :
    LowTerms M X (M.app σ κ) (M.app σ L) (M.app σ Λ) (M.app σ E) (M.app σ V) := by
  let v := fun i : Nat => if i = 2 then κ else if i = 1 then L else if i = 4 then Λ
    else if i = 5 then E else V
  have z : ∀ i, i < 7 → M.mem (v i) Y := by
    intro i _
    unfold v
    split_ifs <;> assumption
  have t := elementary_transfer_parameters el (chart_test M) 7 v vy z
  exact (chart_iff (κ := M.app σ κ) (h.up el tx) (el.1.2 _ ly).1 (el.1.2 _ ay).1
    (el.1.2 _ ey).1 (el.1.2 _ vy).1).mp (t.mp ((chart_iff h ly ay ey vy).mpr w))

end IU13B1.Neeman
