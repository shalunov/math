import IU4102FreshClass
import IU4102InternalBernstein
import IU4102FreshLadder
import IU4102IncidentRoster
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w P b d : V}

/-- An available target either has a unique possible source, or can
be found above any finite bound. -/
def RoomForRows (w : V) (E : V → V → Prop) : Prop :=
  ∀ x, x ∈ w →
    (∃ y, y ∈ w ∧ E x y ∧ ∀ x', x' ∈ w → E x' y → x' = x) ∨
    (∀ b, b ∈ w → ∃ y, y ∈ w ∧ y ∉ b ∧ E x y)

theorem aboveFinite (H : ZF V) (hw : omega w) {A : V → Prop}
    (incl : ∀ x, A x → x ∈ w) (many : emb (el w) A) (bw : b ∈ w) :
    ∃ x, x ∈ w ∧ x ∉ b ∧ A x := by
  obtain ⟨f,gf,fi⟩ := many
  have gf' : maps f w w := retype gf fun _ x ix => incl x (typed gf ix).2
  obtain ⟨n,nw,lim'⟩ := reverseBound H hw gf' fi bw
  obtain ⟨x,nx⟩ := total gf nw
  exact ⟨x,(typed gf' nx).2,fun xb => noSelfMem H n (lim' n x nx xb),(typed gf nx).2⟩

private def UnusedEdge (P x h y : V) : Prop :=
  row P x y ∧ ¬ ∃ i, val h i y ∧ row P i y

private def unusedEdgeF (P x h y : Nat) : F :=
  both (rowF P x y) (.imp (ex (both (valF (h+1) 0 (y+1)) (rowF (P+1) 0 (y+1)))) .bot)

private theorem unusedEdgeS (s : Nat → V) (P x h y : Nat) :
    sat (unusedEdgeF P x h y) s ↔ UnusedEdge (s P) (s x) (s h) (s y) := by
  simp only [unusedEdgeF,UnusedEdge,andS,sat,exS,rowS,valS,push,Not]

private theorem edgeInjection (H : ZF V) (hw : omega w) {E : V → V → Prop}
    (read : ∀ x y, x ∈ w → (row P x y ↔ y ∈ w ∧ E x y)) (room : RoomForRows w E) :
    ∃ f, maps f w w ∧ inj f ∧ ∀ x y, val f x y → E x y := by
  have ow := omegaOrd H hw
  have fn : stepFn (fun x h => firstOn w (UnusedEdge P x h)) w w := by
    intro x xw h gh
    have hit : ∃ y, y ∈ w ∧ UnusedEdge P x h y := by
      rcases room x xw with ⟨y,yw,xy,only⟩|many
      · refine ⟨y,yw,(read x y xw).mpr ⟨yw,xy⟩,?_⟩
        rintro ⟨i,iy,edge⟩
        have ix := (typed gh iy).1
        have iw := ow.1 _ xw i ix
        exact noSelfMem H x ((only i iw ((read i y iw).mp edge).2) ▸ ix)
      obtain ⟨m,mw,bd⟩ := finiteMapBound H hw ow xw xw gh
      obtain ⟨n,nw,mn⟩ := hw.1.2 m mw
      obtain ⟨y,yw,yn,xy⟩ := many n nw
      refine ⟨y,yw,(read x y xw).mpr ⟨yw,xy⟩,?_⟩
      rintro ⟨i,iy,_⟩
      exact yn ((mn y).mpr (bd _ _ (typed gh iy).1 iy))
    obtain ⟨y,first⟩ := firstExists H ow (UnusedEdge P x h) (unusedEdgeF 1 2 3 0)
      (push P (push x fun _ => h)) (by intro; simp only [unusedEdgeS,push]) hit
    exact ⟨y,first.1,fun _ _ => ⟨fun other => firstUnique H ow other first,fun eq => eq.symm ▸ first⟩⟩
  obtain ⟨f,gf,step⟩ := play H ow (fun x h => firstOn w (UnusedEdge P x h))
    (both (.mem 0 3) (both (unusedEdgeF 4 2 1 0)
      (.all (.imp (.mem 0 1) (.imp (unusedEdgeF 5 3 2 0) .bot)))))
    (push w fun _ => P) (by intros; simp only [firstOn,andS,unusedEdgeS,sat,Not,push]) fn
  have edge {x y : V} (xy : val f x y) : row P x y := by
    obtain ⟨h,pre⟩ := pastExists H f x
    exact (step _ (typed gf xy).1 _ pre _ xy).2.1.1
  have avoid {x z y : V} (xy : val f x y) (zy : val f z y) (zx : z ∈ x) : False := by
    obtain ⟨h,pre⟩ := pastExists H f x
    exact (step _ (typed gf xy).1 _ pre _ xy).2.1.2 ⟨z,(valPast pre).mpr ⟨zx,zy⟩,edge zy⟩
  refine ⟨f,gf,?_,fun x y xy => ((read x y (typed gf xy).1).mp (edge xy)).2⟩
  intro x z y xy zy
  rcases comparable H ow (typed gf xy).1 (typed gf zy).1 with (xz|e)|zx
  · exact (avoid zy xy xz).elim
  · exact e
  exact (avoid xy zy zx).elim

/-- A matching in each direction suffices, since the internal
Bernstein graph uses only edges from these two matchings. -/
theorem matchRows (H : ZF V) (hw : omega w) (E : V → V → Prop) (φ : F) (ρ : Nat → V)
    (ev : ∀ y U x, sat φ (push y (push U (push x (push w ρ)))) ↔ E x y)
    (forth : RoomForRows w E) (back : RoomForRows w (fun y x => E x y)) :
    ∃ σ, SlotPermutation w σ ∧ ∀ x y, val σ x y → E x y := by
  obtain ⟨P,read⟩ := rosterTable H w E φ ρ ev
  obtain ⟨Q,rev⟩ := rosterTable H w (fun y x => row P x y) (rowF 4 0 2)
    (fun _ => P) (by intros; simp only [rowS,push])
  have rev' (y x : V) (yw : y ∈ w) : row Q y x ↔ x ∈ w ∧ E x y := by
    rw [rev]
    · exact and_congr_right fun xw => (read x y xw).trans (and_iff_right yw)
    exact yw
  obtain ⟨f,gf,fi,ef⟩ := edgeInjection H hw read forth
  obtain ⟨g,gg,gi,eg⟩ := edgeInjection H hw (E := fun y x => E x y) rev' back
  obtain ⟨σ,gs,si,so,rs⟩ := internalBernstein H gf gi gg fi
  refine ⟨σ,⟨gs,si,so⟩,?_⟩
  intro x y xy
  rcases ((rs _ _).mp xy).2 with ⟨_,xy'⟩|⟨_,yx⟩
  · exact ef _ _ xy'
  exact eg _ _ yx

#print axioms aboveFinite
#print axioms matchRows
end IU4102.Native
