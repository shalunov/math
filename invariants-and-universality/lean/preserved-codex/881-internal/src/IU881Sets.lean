import IU881Statement
open IU16410 IU823FO Classical
noncomputable section
namespace IU881
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i : Γ → N M}

theorem mem_cut (X : M.obj) {p : M.obj → Prop} (d : D (base M) p) (x : M.obj) :
    M.mem x (cut M X p) ↔ M.mem x X ∧ p x := by
  obtain ⟨s,hs⟩ := sep X d
  have e : cut M X p = s := pick_spec hs (fun t ht =>
    M.ext _ _ (fun a => (ht a).trans (hs a).symm))
  rw [e,hs]

theorem mem_graph (X : M.obj) {g : M.obj → M.obj} (d : V (base M) g) (t : M.obj) :
    M.mem t (graphOn M X g) ↔ ∃ x, M.mem x X ∧ t = M.ordered x (g x) := by
  obtain ⟨s,hs⟩ := IU823FO.replace X ((V.root M).ord d)
  have e : graphOn M X g = s := pick_spec hs (fun u hu =>
    M.ext _ _ (fun a => (hu a).trans (hs a).symm))
  rw [e,hs]

theorem rd_graph {X : M.obj} {g : M.obj → M.obj} (d : V (base M) g)
    {x} (hx : M.mem x X) : read M (graphOn M X g) x = g x := by
  apply pick_spec (p:=M.atPair (graphOn M X g) x)
  · exact (mem_graph X d _).mpr ⟨x,hx,rfl⟩
  · intro t ht
    obtain ⟨y,_,e⟩ := (mem_graph X d _).mp ht
    obtain ⟨rfl,eq⟩ := op_inj (M:=M) e
    exact eq

theorem maps_graph {X Y : M.obj} {g : M.obj → M.obj} (d : V (base M) g)
    (ok : ∀ x, M.mem x X → M.mem (g x) Y) : Maps M X Y (graphOn M X g) := by
  refine ⟨fun t => (mem_graph X d t).trans (exists_congr fun x =>
    and_congr_right fun hx => ?_),fun x hx => ?_⟩
  · rw [rd_graph d hx]
  · rw [rd_graph d hx]; exact ok x hx

theorem maps_ext {X Y f g : M.obj} (hf : Maps M X Y f) (hg : Maps M X Y g)
    (e : ∀ x, M.mem x X → read M f x = read M g x) : f = g := by
  apply M.ext
  intro t
  rw [hf.1,hg.1]
  exact exists_congr fun x => and_congr_right fun hx => by rw [e x hx]

theorem dsub (a : V A f) (b : V A g) : D A (fun x => M.sub (f x) (g x)) := by
  unfold Sets.sub; fo

theorem vpow (a : V A f) : V A (fun x => M.power (f x)) := by
  apply V.spec (r:=fun x y => ∀ z, M.mem z y ↔ M.sub z (f x))
  · apply D.all; apply D.iff; · fo
    apply dsub <;> fo
  · exact fun x y => ⟨fun h => M.ext _ _ fun z => (h z).trans (M.power_spec _ _).symm,
      by rintro rfl; exact M.power_spec _⟩

theorem vcut {p : Γ → M.obj → Prop} (a : V A f)
    (d : D A.up fun t => p t.1 t.2) :
    V A (fun x => cut M (f x) (p x)) := by
  apply V.pick (r:=fun x y => ∀ z, M.mem z y ↔ M.mem z (f x) ∧ p x z) (V.const _)
  apply D.all; apply D.iff; · fo
  apply D.and; · fo
  apply D.pull (B:=A.up.up) (r:=fun t => (t.1.1,t.2)) d
  intro t ht
  rcases ht with rfl|⟨v,hv,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,.inr ⟨v,hv,rfl⟩,rfl⟩

theorem vgraph {p : Γ → M.obj → M.obj} (a : V A f)
    (d : V A.up fun t => p t.1 t.2) :
    V A (fun x => graphOn M (f x) (p x)) := by
  apply V.pick (r:=fun x y => ∀ z, M.mem z y ↔ ∃ w, M.mem w (f x) ∧ z = M.ordered w (p x w))
    (V.const _)
  apply D.all; apply D.iff; · fo
  apply D.ex; apply D.and; · fo
  apply V.eq; · fo
  apply V.ord; · fo
  apply V.pull (B:=A.up.up.up) (r:=fun t => (t.1.1.1,t.2)) d
  intro t ht
  rcases ht with rfl|⟨v,hv,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,.inr ⟨_,.inr ⟨v,hv,rfl⟩,rfl⟩,rfl⟩

theorem allR {p : Γ → Real M → Prop}
    (d : D A.up (fun x => p x.1 (view M x.2))) : D A (fun x => ∀ n, p x n) :=
  (D.all (r:=fun a x => p a (view M x)) d).congr fun _ =>
    ⟨fun h n => by simpa only [view_eq] using h n.v,fun h _ => h _⟩

syntax "fs881" : tactic
macro_rules
  | `(tactic| fs881) => `(tactic| first
    | with_reducible apply dsub | with_reducible apply vpow
    | with_reducible apply vcut | with_reducible apply vgraph
    | with_reducible apply V.degree | with_reducible apply allR | fo5)
macro "sets881" : tactic => `(tactic| repeat' fs881)

theorem mem_cross (X Y t : M.obj) : M.mem t (cross M X Y) ↔
    ∃ x y, M.mem x X ∧ M.mem y Y ∧ t = M.ordered x y := by
  unfold cross
  rw [mem_cut _ (by fo)]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,y,hx,hy,rfl⟩ := h
  have i := (M.union_spec (M.pair X Y) x).mpr ⟨X,(M.pair_spec _ _ _).mpr (.inl rfl),hx⟩
  have j := (M.union_spec (M.pair X Y) y).mpr ⟨Y,(M.pair_spec _ _ _).mpr (.inr rfl),hy⟩
  apply (M.power_spec _ _).mpr
  intro p hp; apply (M.power_spec _ _).mpr
  intro z hz
  rcases (M.pair_spec _ _ _).mp hp with rfl|rfl
  · rcases (M.pair_spec _ _ _).mp hz with rfl|rfl <;> exact i
  · rcases (M.pair_spec _ _ _).mp hz with rfl|rfl
    · exact i
    · exact j

theorem in_cross {X Y x y : M.obj} (hx : M.mem x X) (hy : M.mem y Y) :
    M.mem (M.ordered x y) (cross M X Y) := (mem_cross X Y _).mpr ⟨x,y,hx,hy,rfl⟩

theorem mem_vectors (I t : M.obj) : M.mem t (vectors M I) ↔ Maps M I (degrees M) t := by
  unfold vectors arrows
  rw [mem_cut _ (by unfold Maps; fo)]
  refine ⟨And.right,fun h => ⟨(M.power_spec _ _).mpr ?_,h⟩⟩
  intro u hu
  obtain ⟨x,hx,rfl⟩ := (h.1 u).mp hu
  exact in_cross hx (h.2 _ hx)

theorem in_degrees (r : Real M) : M.mem (degree r) (degrees M) := by
  unfold degrees
  apply (mem_cut _ (by sets881) _).mpr
  refine ⟨(M.power_spec _ _).mpr ?_,r,rfl⟩
  intro s hs
  obtain ⟨y,rfl,_,_⟩ := (degree_spec r _).mp hs
  exact (M.power_spec _ _).mpr y.sub

theorem mem_degrees (t : M.obj) : M.mem t (degrees M) ↔ ∃ r : Real M, t = degree r := by
  refine ⟨fun h => ?_,by rintro ⟨r,rfl⟩; exact in_degrees r⟩
  unfold degrees at h
  rw [mem_cut _ (by sets881)] at h
  exact h.2

theorem mem_pull (X f B x : M.obj) :
    M.mem x (pull M X f B) ↔ M.mem x X ∧ M.mem (read M f x) B := by
  unfold pull; rw [mem_cut _ (by fo)]

theorem pull_sub (X f B : M.obj) : M.sub (pull M X f B) X :=
  fun _ hx => ((mem_pull _ _ _ _).mp hx).1
end IU881
