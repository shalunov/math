import IU851Payoff

open IU16410 IU823FO
noncomputable section
namespace IU851
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1350000
set_option maxRecDepth 2500

def pairs (M : Model.{u}) (Y : M.obj) (P : M.obj → M.obj → Prop) :=
  Cut M (M.power (M.power (cup M (C M) Y))) fun t =>
    ∃ r y, M.mem r (C M) ∧ M.mem y Y ∧ t = M.ordered r y ∧ P r y

def liftTest (M : Model.{u}) (q H : M.obj) :=
  pairs M (C M) fun r x => M.atPair H r (read M q x)

def descendTest (M : Model.{u}) (Y q G : M.obj) :=
  pairs M Y fun r y => ∃ x, M.mem x (C M) ∧ read M q x = y ∧ M.atPair G r x

def Saturated (M : Model.{u}) (q G : M.obj) :=
  ∀ r x z, M.mem r (C M) → M.mem x (C M) → M.mem z (C M) →
    read M q x = read M q z → M.atPair G r x → M.atPair G r z

def Exact (M : Model.{u}) (Y H : M.obj) (P : M.obj → M.obj → Prop) :=
  ∀ t, M.mem t H ↔ ∃ r y, M.mem r (C M) ∧ M.mem y Y ∧ t = M.ordered r y ∧ P r y

theorem pairs_exact (Y : M.obj) (P : M.obj → M.obj → Prop)
    (d : D (base M) (fun t => ∃ r y, M.mem r (C M) ∧ M.mem y Y ∧
      t = M.ordered r y ∧ P r y)) :
    Exact M Y (pairs M Y P) P := by
  intro t
  rw [pairs,cut_spec _ d]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨r,y,hr,hy,rfl,_⟩ := h
  exact tuple_bound ((mem_cup _ _ _).mpr (.inl hr)) ((mem_cup _ _ _).mpr (.inr hy))

theorem lift_exact (q H : M.obj) :
    Exact M (C M) (liftTest M q H) (fun r x => M.atPair H r (read M q x)) := by
  apply pairs_exact
  unfold Sets.atPair
  fo

theorem descend_exact (Y q G : M.obj) :
    Exact M Y (descendTest M Y q G) (fun r y =>
      ∃ x, M.mem x (C M) ∧ read M q x = y ∧ M.atPair G r x) := by
  apply pairs_exact
  unfold Sets.atPair
  fo

theorem Exact.rel {Y H : M.obj} {P : M.obj → M.obj → Prop} (h : Exact M Y H P) :
    Rel M Y H := by
  intro t ht
  obtain ⟨r,y,hr,hy,e,_⟩ := (h t).mp ht
  exact ⟨r,y,hr,hy,e⟩

theorem Exact.test {Y H : M.obj} {P : M.obj → M.obj → Prop} (h : Exact M Y H P)
    {r y : M.obj} (hr : M.mem r (C M)) (hy : M.mem y Y) : M.atPair H r y ↔ P r y := by
  constructor
  · intro a
    obtain ⟨t,z,_,_,e,p⟩ := (h _).mp a
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
    exact p
  · exact fun p => (h _).mpr ⟨r,y,hr,hy,rfl,p⟩

theorem rel_ext {Y A B : M.obj} (a : Rel M Y A) (b : Rel M Y B)
    (e : ∀ r y, M.mem r (C M) → M.mem y Y → (M.atPair A r y ↔ M.atPair B r y)) :
    A = B := by
  apply M.ext
  intro t
  constructor
  · intro i
    obtain ⟨r,y,hr,hy,rfl⟩ := a _ i
    exact (e r y hr hy).mp i
  · intro i
    obtain ⟨r,y,hr,hy,rfl⟩ := b _ i
    exact (e r y hr hy).mpr i

theorem lift_row {Y q r : M.obj} (hq : Surjection M Y q) (hr : M.mem r (C M)) (H : M.obj) :
    row M (C M) (liftTest M q H) r = pre M q (row M Y H r) := by
  apply M.ext
  intro x
  rw [mem_row,mem_pre,mem_row]
  apply and_congr_right
  intro hx
  rw [and_iff_right (hq.1.2 _ hx)]
  exact (lift_exact q H).test hr hx

theorem lift_col {x : M.obj} (hx : M.mem x (C M)) (q H : M.obj) :
    col M (liftTest M q H) x = col M H (read M q x) := by
  apply M.ext
  intro r
  rw [mem_col,mem_col]
  exact and_congr_right fun hr => (lift_exact q H).test hr hx

theorem lift_saturated (q H : M.obj) : Saturated M q (liftTest M q H) := by
  intro r x z hr hx hz e h
  rw [(lift_exact q H).test hr hx,e] at h
  exact ((lift_exact q H).test hr hz).mpr h

theorem descend_lift {Y q H : M.obj} (hq : Surjection M Y q) (h : Rel M Y H) :
    descendTest M Y q (liftTest M q H) = H := by
  apply rel_ext (descend_exact _ _ _).rel h
  intro r y hr hy
  rw [(descend_exact _ _ _).test hr hy]
  constructor
  · rintro ⟨x,hx,rfl,e⟩
    exact ((lift_exact _ _).test hr hx).mp e
  · intro e
    obtain ⟨x,hx,rfl⟩ := hq.2 y hy
    exact ⟨x,hx,rfl,((lift_exact _ _).test hr hx).mpr e⟩

theorem lift_descend {Y q G : M.obj} (hq : Surjection M Y q)
    (g : Rel M (C M) G) (sat : Saturated M q G) :
    liftTest M q (descendTest M Y q G) = G := by
  apply rel_ext (lift_exact _ _).rel g
  intro r x hr hx
  rw [(lift_exact _ _).test hr hx,(descend_exact _ _ _).test hr (hq.1.2 _ hx)]
  exact ⟨fun ⟨z,hz,e,t⟩ => sat r z x hr hz hx e t,fun h => ⟨x,hx,rfl,h⟩⟩

#print axioms descend_lift
#print axioms lift_descend
end IU851
