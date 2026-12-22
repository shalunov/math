module
public import ImplicitMixed14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.SurfaceSigns
open SurfaceCount Product14
variable {I α : Type} {U : Set (α → ℂ)} {n r : ℕ}

def orientation (j : Fin (n+1)) := Equiv.swap (0 : Fin (n+1)) j

def valueAt (q : Equation I n) (j : Fin (n+1)) (w : List (Fin n)) (x : I → ℝ) (z : Space (n+1)) :=
  let e := orientation j
  mixed (anchored q e (fun i => i.elim (z (e 0)) x)) w (baseAt e z)

theorem valueGraph (q : Equation I n) (j : Fin (n+1)) (w : List (Fin n)) :
    SliceGraph false (valueAt q j w) := by
  let e := orientation j
  intro α U x z y hx hz hy
  apply mixedForm (anchorForm q e) w (x := fun a i => i.elim (z a (e 0)) (x a)) _
    (z := fun a => baseAt e (z a)) (fun i => hz (e i.succ)) hy
  rintro (_|k)
  · exact hz (e 0)
  exact hx k

/-- The marked jet is the derivative of every actual locally unique implicit graph,
including every analytic chart returned by the sector decomposition. -/
theorem value_of_branch (q : Equation I n) (j : Fin (n+1)) (x : I → ℝ) (z : Space (n+1))
    (g : Space n → ℝ) (hc : ContinuousAt g (baseAt (orientation j) z))
    (he : g (baseAt (orientation j) z) = z (orientation j 0))
    (hs : ∀ᶠ v in 𝓝 (baseAt (orientation j) z), val q (x,putL (orientation j) (v,g v)) = 0)
    (hu : ∀ᶠ w in 𝓝 (baseAt (orientation j) z,z (orientation j 0)),
      val q (x,putL (orientation j) w) = 0 → g w.1 = w.2)
    (w : List (Fin n)) :
    valueAt q j w x z = mixed g w (baseAt (orientation j) z) :=
  (mixed_germ (anchor_germ q (orientation j) x _ _ g hc he hs hu) w).self_of_nhds

def sgn3 (v : ℝ) : Fin 3 := if v < 0 then 0 else if v = 0 then 1 else 2

theorem signForm (k : Fin 3) {u : α → ℝ} (hu : T false U u) :
    Form false U (fun a => sgn3 (u a) = k) := by
  fin_cases k
  · exact (lt hu (c 0)).congr fun a => by simp [sgn3]; split_ifs <;> norm_num at *
  · apply (eq hu (c 0)).congr
    intro a
    by_cases h : u a < 0
    · simp [sgn3,h,h.ne]
    simp [sgn3,h]
  apply (lt (c 0) hu).congr
  intro a
  by_cases h : u a < 0
  · simp [sgn3,h,not_lt.mpr h.le]
  by_cases h' : u a = 0
  · simp [sgn3,h']
  simp [sgn3,h,h',lt_of_le_of_ne (le_of_not_gt h) (Ne.symm h')]

def signPiece (q : Equation I n) (j : Fin (n+1)) (W : Finset (List (Fin n))) (s : W → Fin 3)
    (x : I → ℝ) := {z ∈ sector q j x | ∀ w : W, sgn3 (valueAt q j w.1 x z) = s w}

theorem pieceFormat (q : Equation I n) (j : Fin (n+1)) (W : Finset (List (Fin n))) (s : W → Fin 3) :
    Format false (signPiece q j W s) := by
  let T := joint (parameters I) (vars (n+1))
  have hx : V false T Prod.fst := fun i => .var (.inl ⟨_,⟨i,rfl⟩,rfl⟩)
  have hz : V false T Prod.snd := fun k => .var (.inr ⟨_,⟨k,rfl⟩,rfl⟩)
  refine (sector_format q j).conj (Form.all _ (fun (w : W) => ?_))
  let P := fun (a : (I → ℝ) × Space (n+1)) y => valueAt q j w.1 a.1 a.2 = y ∧ sgn3 y = s w
  apply (ex P ((valueGraph q j w.1 (wv hx) (wv hz) (fresh false T)).conj
    (signForm (s w) (fresh false T)))).congr
  intro a
  simp [P]

theorem piece_partition (q : Equation I n) (j : Fin (n+1)) (W : Finset (List (Fin n)))
    (x : I → ℝ) (z : Space (n+1)) :
    z ∈ sector q j x ↔ ∃! s : W → Fin 3, z ∈ signPiece q j W s x := by
  constructor
  · intro h
    refine ⟨fun w => sgn3 (valueAt q j w.1 x z),⟨h,fun _ => rfl⟩,?_⟩
    exact fun s hs => funext fun w => (hs.2 w).symm
  rintro ⟨_,hs,_⟩
  exact hs.1

theorem sign_cell_count (W : Finset (List (Fin n))) :
    Fintype.card (W → Fin 3) = 3 ^ W.card := by simp

def JetSignGate (r : ℕ) (W : Finset (List (Fin 2))) :=
  ∀ {I : Type} [Fintype I] (q : Equation I 2) (j : Fin 3) (s : W → Fin 3),
    ∃ K B : ℕ, ∀ x, cover 2 r K B (signPiece q j W s x)

theorem sign_iff (W : Finset (List (Fin 2))) : SectorGate r ↔ JetSignGate r W := by
  constructor
  · intro h I inst q j s
    obtain ⟨k,b,H⟩ := h q j
    refine ⟨k,b,fun x => ?_⟩
    obtain ⟨f,hf,hc⟩ := H x
    exact ⟨f,hf,fun z hz => hc z hz.1⟩
  intro h I inst q j
  classical
  choose k b H using h q j
  obtain ⟨B,hB⟩ := Finite.bddAbove_range b
  refine ⟨Fintype.card (Σ s, Fin (k s)),B,fun x => ?_⟩
  apply gather (k := k) (fun s => signPiece q j W s x)
    (fun s => increase (H s x) (hB (mem_range_self s)))
  intro z hz
  exact ((piece_partition q j W x z).mp hz).exists

theorem surface_jet_sign_iff (hr : 0 < r) (W : Finset (List (Fin 2))) :
    SurfaceAtlas false r ↔ JetSignGate r W := (surface_sector_iff hr).trans (sign_iff W)
end EAC.ResultI.Count.HP.Uniform.SurfaceSigns
end
