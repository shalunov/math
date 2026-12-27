import BridgeOpen824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU823FO IU821FO
namespace Brief824.Degree
open Relative
universe u
variable {M : Model.{u}} (h : ZF M.toSets) {U : Real M} {j : N M} {T : M.obj}

include h
/-- Transport the given numerical injection to the internal graph of bookings.
The construction does not select an external family of finite maps. -/
theorem word_bookings (j n : N M) (e : M.obj) :
    ∃ J, ∀ s t v, M.Map s n.v M.two → M.Map t j.v M.two → M.Map v n.v M.two →
      (job M.toSets J s t v ↔
        val M e (cp (wordIndex n s) (wordIndex j t)) = wordIndex n v) := by
  let P := fun p : M.obj => ∃ s t v, p = M.ordered (M.ordered s t) v ∧
      val M e (cp (wordIndex n s) (wordIndex j t)) = wordIndex n v
  have d : D (base M) P := by
    apply D.ex
    apply D.ex
    apply D.ex
    let a := (V.last (base M)).up.up
    let b := (V.last (base M).up).up
    let c := V.last (base M).up.up
    let u := wordIndexD (Num.const n) a
    let v := wordIndexD (Num.const j) b
    exact ((V.root M).up.up.up.eq ((a.ord b).ord c)).and
      ((Num.val (V.const e) (u.cp v)).eq (wordIndexD (Num.const n) c))
  obtain ⟨L,l⟩ := level_exists h n.ok
  obtain ⟨K,k⟩ := level_exists h j.ok
  obtain ⟨J,t⟩ := sep (prodBound M.toSets (prodBound M.toSets L K) L) d
  refine ⟨J,?_⟩
  intro s u v ms mu mv
  have a := bounded_pair h (bounded_pair h ((l _).mpr ms) ((k _).mpr mu)) ((l _).mpr mv)
  rw [job,Sets.atPair,t,and_iff_right a]
  constructor
  · rintro ⟨x,y,z,r,i⟩
    obtain ⟨b,rfl⟩ := h.ordered_inj r
    obtain ⟨rfl,rfl⟩ := h.ordered_inj b
    exact i
  · exact fun i => ⟨s,u,v,rfl,i⟩

theorem markGraph_small (m : markGraph U j T) (b : IU821FO.Bound U j) :
    smallOpen M.toSets T j.v := by
  intro p np
  let n : N M := ⟨p,np⟩
  obtain ⟨e,r,i⟩ := b n
  obtain ⟨B,t⟩ := word_hits h U j n
  obtain ⟨J,w⟩ := word_bookings h j n e
  have slot (s u) (a : M.mem s B) (_mu : M.Map u j.v M.two) :
      Slot U j n (cp (wordIndex n s) (wordIndex j u)) :=
    ⟨_,_,rfl,((t s).mp a).2,streamReal M u,rfl⟩
  refine ⟨B,fun _ u => (t _).mpr ⟨u.1,markGraph_hit h m u⟩,J,?_,?_⟩
  · intro s v u mu
    obtain ⟨y,my,q⟩ := wordIndex_onto h (r _ (slot s u v mu))
    exact ⟨y,my,(w s u y ((t s).mp v).1 mu my).mpr q.symm⟩
  · intro s a u y v bs ba mu my mv x z
    have ms := ((t s).mp bs).1
    have ma := ((t a).mp ba).1
    have e₁ := (w _ _ _ ms mu mv).mp x
    have e₂ := (w _ _ _ ma my mv).mp z
    obtain ⟨l₁,l₂⟩ := cp_inj (i _ _ (slot s u bs mu) (slot a y ba my) (e₁.trans e₂.symm))
    exact ⟨wordIndex_injective h ms ma l₁,wordIndex_injective h mu my l₂⟩

theorem move_open_bound (b : IU821FO.Bound U j) :
    ∃ T, smallOpen M.toSets T j.v ∧
      ∀ a, openCover M.toSets T (graphOf (bit a)) ↔ OpenAt U j a := by
  obtain ⟨V,m⟩ := make_markGraph h U j
  exact ⟨V,markGraph_small h m b,markGraph_read h m⟩
end Brief824.Degree
