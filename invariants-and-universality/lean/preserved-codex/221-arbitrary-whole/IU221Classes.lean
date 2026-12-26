import IU221Coordinates
open IU16410 IU823FO IU821FO IU222FO
noncomputable section
namespace IU221FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}
variable {I e a Y F H : M.obj}

/-- Elements of Y are the nonempty blocks themselves. -/
def Partition (M : Model.{u}) (Y : M.obj) :=
  (∀ C, M.mem C Y → (∃ z : Real M, M.mem z.v C) ∧
    M.sub C (M.power M.omega) ∧ CountableIn M C) ∧
  (∀ z : Real M, ∃ C, M.mem C Y ∧ M.mem z.v C ∧
    ∀ B, M.mem B Y → M.mem z.v B → B = C)

/-- Exact graph of a total function from degree arrays to Y. -/
def Into (M : Model.{u}) (I Y F : M.obj) :=
  (∀ z, M.mem z F ↔ ∃ t, DegreesAt M I t ∧ z = M.ordered t (read M F t)) ∧
    ∀ t, DegreesAt M I t → M.mem (read M F t) Y

theorem cell_mem (h : Into M I Y F) (e a : M.obj) (r : Real M) :
    M.mem (cell I e a F r) Y := h.2 _ (draw_degrees _ _ _ _)

theorem disjoint (h : Partition M Y) {B C : M.obj} (u : M.mem B Y) (v : M.mem C Y)
    {r : Real M} (b : M.mem r.v B) (c : M.mem r.v C) : B = C := by
  obtain ⟨_,_,_,hu⟩ := h.2 r
  exact (hu B u b).trans (hu C v c).symm

/-- Each digit of every listed real is explicitly marked, including zeros. -/
def Item (w : Real M) (i : N M) (z : Real M) :=
  ∀ j b, Mark w (cp i j) b ↔ bit z j = b

def Complete (w : Real M) (C : M.obj) :=
  (∀ i, ∃ z : Real M, Item w i z ∧ M.mem z.v C) ∧
    ∀ z : Real M, M.mem z.v C → ∃ i, Item w i z

theorem item_unique {w : Real M} {i : N M} {z t : Real M}
    (u : Item w i z) (v : Item w i t) : z = t :=
  Real.by_bit fun j => (u j _).mp ((v j _).mpr rfl)

theorem completeD (v : RV A x) (u : V A f) :
    D A (fun t => Complete (x t) (f t)) := by
  unfold Complete Item
  jl <;> exact v.up.up.up.up

/-- Countability is invoked on one class. Every unused slot repeats a member. -/
theorem complete_exists (h : Partition M Y) {C : M.obj} (c : M.mem C Y) :
    ∃ w : Real M, Complete w C := by
  obtain ⟨⟨z,hz⟩,_,q,hq,inj⟩ := h.1 _ c
  let R (i : N M) (u : M.obj) := M.mem u C ∧ read M q u = i.v
  let get (i : N M) := pick z.v (R i)
  let r (i : N M) := view M (get i)
  have found (u : Real M) (hu : M.mem u.v C) : ∃ i, r i = u := by
    let i : N M := ⟨_,hq _ hu⟩
    have v : get i = u.v := pick_spec (p:=R i) ⟨hu,rfl⟩ fun t ht =>
      inj t u.v ht.1 hu ht.2
    exact ⟨i,by rw [show r i = view M (get i) from rfl,v,view_eq]⟩
  have mem (i : N M) : M.mem (r i).v C := by
    have t : M.mem (get i) C := by
      rcases (pick_iff z.v (R i) (get i)).mp rfl with ⟨a,_⟩|⟨a,_⟩
      · exact a.1
      · rwa [a]
    let u : Real M := ⟨_,(M.power_spec _ _).mp ((h.1 _ c).2.1 _ t)⟩
    have e : r i = u := view_eq u
    rw [e]; exact t
  let P (l b : N M) := bit (r (lo l)) (hi l) = b
  obtain ⟨w,hw⟩ := mark_set P (by
    unfold P r get
    apply Num.eq
    apply bitD
    · apply RV.view
      apply V.pick (r:=fun t => R (lo (lo (asN M t)))) (V.const _)
      unfold R; jl
    · jl
    · jl)
  have ok (i : N M) : Item w i (r i) := by
    intro j b
    simp only [hw,P,lo_cp,hi_cp]
  refine ⟨w,fun i => ⟨_,ok i,mem i⟩,fun u hu => ?_⟩
  obtain ⟨i,rfl⟩ := found u hu
  exact ⟨i,ok i⟩

def TableFor (I e a F : M.obj) (R : M.obj) :=
  Typed M R ∧ Total M R ∧ ∀ s w, Rel R s w ↔ Complete w (cell I e a F s)

theorem table_exists (p : Partition M Y) (f : Into M I Y F) (e a : M.obj) :
    ∃ R, TableFor I e a F R := by
  let T (z : M.obj) := ∃ x w : Real M,
    z = M.ordered x.v w.v ∧ Complete w (cell I e a F x)
  have d : D (base M) T := by
    apply D.exR; apply D.exR
    let x := RV.view (V.last (base M))
    let w := RV.view (V.last (base M).up)
    exact ((V.root M).up.up.eq (x.up.v.ord w.v)).and (completeD w (cellD x.up I e a F))
  obtain ⟨R,h⟩ := sep (M.power (M.power (M.power M.omega))) d
  have eq (x w : Real M) : Rel R x w ↔ Complete w (cell I e a F x) := by
    rw [Rel,h]
    constructor
    · rintro ⟨_,u,v,r,t⟩
      obtain ⟨l,k⟩ := op_inj (M:=M) r
      rwa [Real.ext l,Real.ext k]
    · exact fun t => ⟨pair_bound ((M.power_spec _ _).mpr x.sub)
        ((M.power_spec _ _).mpr w.sub),x,w,rfl,t⟩
  refine ⟨R,fun z hz => ?_,fun x => ?_,eq⟩
  · obtain ⟨x,w,r,_⟩ := ((h z).mp hz).2
    exact ⟨x,w,r⟩
  · obtain ⟨w,t⟩ := complete_exists p (cell_mem f e a x)
    exact ⟨w,(eq _ _).mpr t⟩

theorem local_lists (ad : AD M) (p : Partition M Y) (f : Into M I Y F) (e a : M.obj) :
    ∃ R, TableFor I e a F R ∧ Selection M R := by
  obtain ⟨R,t⟩ := table_exists p f e a
  exact ⟨R,t,printed_local_selection_821 M ad R t.1 t.2.1⟩

end IU221FO
