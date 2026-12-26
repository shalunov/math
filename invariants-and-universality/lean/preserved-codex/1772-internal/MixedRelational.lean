import MixedSizes
/-! Coordinate-free internal relation tests. No roster, coordinate
matrix or existence of a successful family appears in these tests. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Internal
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {J K : Type u} {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "V" => DeltaCount.Stage r
local notation "L" => (ordLabel r.ord)
local notation "M" => BooleanSimpleGraph B V
variable {c d : PosetRO P}


variable {m : Mode r} {a b : PosetRO P}
variable {U D T H E x y z w R : Name (PosetRO P)}


structure Raw (m : Mode r) (a : B) (U D T H E : N) : Prop where
  total : ∀ x, a ⊓ mem x U ≤ ⨆ y, mem y T ⊓ mem (pair x y) E
  one : OneOne a E
  signs : ∀ b, b ≤ a → ∀ x y z w, b ≤ mem (pair x y) E → b ≤ mem (pair z w) E →
    (b ≤ mem (pair x z) D ↔ b ≤ mem (pair y w) H)
  reverse : m.val → ∀ b, b ≤ a → ∀ x y, b ≤ mem (pair x y) E → ∃ R, Back b U D x T H y R
  dist : m.iso → ∀ b, b ≤ a → ∀ x y z w, b ≤ mem (pair x y) E → b ≤ mem (pair z w) E →
    ∀ n, b ≤ walk U D n x z ↔ b ≤ walk T H n y w

theorem raw_of_truth (h : a ≤ truth m U D T H E) : Raw m a U D T H E :=
  ⟨fun _ => truth_total (inf_le_left.trans h) inf_le_right,
    fun _ hb => truth_inj m U D T H E _ (hb.trans h),
    fun _ hb _ _ _ _ hx hz => (truth_signs (hb.trans h) hx hz).1,
    fun val _ hb _ _ hx => truth_back (hb.trans h) hx val,
    fun iso _ hb _ _ _ _ hx hz => (truth_signs (hb.trans h) hx hz).2 iso⟩

variable {X Y : Graph P r} {i j k l : DeltaCount.Stage r}

theorem row_one (h : OneOne a E) :
    (∀ i j k, j ≠ k → a ⊓ rows X Y a E i j ⊓ rows X Y a E i k = ⊥) ∧
    (∀ i k j, i ≠ k → a ⊓ rows X Y a E i j ⊓ rows X Y a E k j = ⊥) := by
  constructor
  · intro i j k ne
    let b := a ⊓ rows X Y a E i j ⊓ rows X Y a E i k
    have eq := (h b (inf_le_left.trans inf_le_left) (X.pts.val i) (Y.pts.val j)
      (X.pts.val i) (Y.pts.val k) (inf_le_left.trans (inf_le_right.trans inf_le_right))
      (inf_le_right.trans inf_le_right)).mp (same _ _)
    exact bot_unique ((le_inf (le_inf
      (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))
      (inf_le_right.trans (inf_le_left.trans inf_le_right))) eq).trans (Y.pts.sep j k ne))
  · intro i k j ne
    let b := a ⊓ rows X Y a E i j ⊓ rows X Y a E k j
    have eq := (h b (inf_le_left.trans inf_le_left) (X.pts.val i) (Y.pts.val j)
      (X.pts.val k) (Y.pts.val j) (inf_le_left.trans (inf_le_right.trans inf_le_right))
      (inf_le_right.trans inf_le_right)).mpr (same _ _)
    exact bot_unique ((le_inf (le_inf
      (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))
      (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))) eq).trans
        (X.pts.sep i k ne))

theorem Back.coordinates (h : Back a X.vertices X.edges (X.pts.val i)
    Y.vertices Y.edges (Y.pts.val j) R) (xi : a ≤ X.pts.live i) (xzone : a ≤ X.zone)
    (yj : a ≤ Y.pts.live j) :
    ReverseNeighbors a X.mat Y.mat i j := by
  obtain ⟨hu,hm⟩ := row_one (X := Y) (Y := X) h.1
  refine ⟨rows Y X a R,?_,hm,hu⟩
  intro k
  let b := a ⊓ Y.mat.bit j k
  have hk : b ≤ Y.pts.live k := inf_le_right.trans (Y.right j k)
  have sub : b ≤ a ⊓ adjacent Y.vertices Y.edges (Y.pts.val j) (Y.pts.val k) :=
    le_inf inf_le_left (le_inf (hk.trans (Y.pts.member k))
      ((Y.edge (inf_le_left.trans yj) hk).mpr inf_le_right))
  refine casesOnJoin (sub.trans (h.2 _)) fun w c hc hw => ?_
  have index := le_inf (hc.trans (inf_le_left.trans xzone))
    (hw.trans (inf_le_left.trans inf_le_left))
  rw [X.pts.exactMem] at index
  refine casesOnJoin index fun l d hd hl => le_iSup_of_le l ?_
  have base := hd.trans (hc.trans inf_le_left)
  have eq := hl.trans inf_le_right
  have live := hl.trans inf_le_left
  exact le_inf (le_inf (le_inf (le_inf base (hd.trans (hc.trans hk))) live)
    (transport (pair_congr (same _ _) eq) (same _ _) (hd.trans (hw.trans inf_le_right))))
    ((X.edge (base.trans xi) live).mp (transport (pair_congr (same _ _) eq) (same _ _)
      (hd.trans (hw.trans (inf_le_left.trans inf_le_right)))))

theorem context_eq {v w : B} (h : ∀ t, t ≤ a → (t ≤ v ↔ t ≤ w)) :
    a ⊓ v = a ⊓ w :=
  le_antisymm (le_inf inf_le_left ((h _ inf_le_left).mp inf_le_right))
    (le_inf inf_le_left ((h _ inf_le_left).mpr inf_le_right))

theorem Raw.coordinates (h : Raw m a U D T H E) (le : b ≤ a)
    (u : b ≤ beq U X.vertices) (d : b ≤ beq D X.edges)
    (t : b ≤ beq T Y.vertices) (g : b ≤ beq H Y.edges)
    (xz : b ≤ X.zone) (yz : b ≤ Y.zone) : Embeds m b X Y := by
  let f := rows X Y b E
  have hf : Supported b X Y f := fun _ _ => inf_le_left
  have total (i : V) : b ⊓ X.pts.live i ≤ ⨆ j, f i j := by
    have step : b ⊓ X.pts.live i ≤ a ⊓ mem (X.pts.val i) U :=
      le_inf (inf_le_left.trans le) (transport (same _ _) (flipEq (inf_le_left.trans u))
        (inf_le_right.trans (X.pts.member i)))
    refine casesOnJoin (step.trans (h.total _)) fun z c hc hz => ?_
    have sub := hc.trans inf_le_left
    have idx := le_inf (sub.trans yz) (transport (same _ _) (sub.trans t) (hz.trans inf_le_left))
    rw [Y.pts.exactMem] at idx
    refine casesOnJoin idx fun j e he hj => le_iSup_of_le j ?_
    exact le_inf (le_inf (he.trans hc) (hj.trans inf_le_left))
      (transport (pair_congr (same _ _) (hj.trans inf_le_right)) (same _ _)
        (he.trans (hz.trans inf_le_right)))
  obtain ⟨hu,hm⟩ := row_one (X := X) (Y := Y) (a := b) (E := E)
    (fun _ h' => h.one _ (h'.trans le))
  refine ⟨relation X Y f,?_⟩
  dsimp only
  rw [rows_exact hf,beq_refl]
  refine ⟨le_top,total,hu,hm,?_,?_,?_⟩
  · intro i k j l
    apply context_eq
    intro s hs
    have p := hs.trans (inf_le_left.trans inf_le_right)
    have q := hs.trans inf_le_right
    have sb := hs.trans (inf_le_left.trans inf_le_left)
    have sign := h.signs s (sb.trans le) _ _ _ _ (p.trans inf_le_right) (q.trans inf_le_right)
    rw [← X.edge (p.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
      (q.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))),
      ← Y.edge (p.trans (inf_le_left.trans inf_le_right)) (q.trans (inf_le_left.trans inf_le_right))]
    exact ⟨fun e => transport (same _ _) (sb.trans g) (sign.mp
      (transport (same _ _) (flipEq (sb.trans d)) e)),fun e =>
        transport (same _ _) (sb.trans d) (sign.mpr (transport (same _ _) (flipEq (sb.trans g)) e))⟩
  · intro val i j
    let s := b ⊓ f i j
    have sb : s ≤ b := inf_le_left
    obtain ⟨R,hr⟩ := h.reverse val s (sb.trans le) (X.pts.val i) (Y.pts.val j)
      (inf_le_right.trans inf_le_right)
    exact (hr.sub le_rfl (sb.trans u) (sb.trans d) (sb.trans t) (sb.trans g) (same _ _)).coordinates
      (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))) (sb.trans xz)
      (inf_le_right.trans (inf_le_left.trans inf_le_right))
  · intro iso i k j l n
    apply context_eq
    intro s hs
    have p := hs.trans (inf_le_left.trans inf_le_right)
    have q := hs.trans inf_le_right
    have sb := hs.trans (inf_le_left.trans inf_le_left)
    have near := h.dist iso s (sb.trans le) _ _ _ _ (p.trans inf_le_right) (q.trans inf_le_right) n
    rw [← X.atMost (p.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
      (q.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))),
      ← Y.atMost (p.trans (inf_le_left.trans inf_le_right)) (q.trans (inf_le_left.trans inf_le_right))]
    exact ⟨fun e => walk_sub (sb.trans t) (sb.trans g) (same _ _) (same _ _) n
      (near.mp (walk_sub (flipEq (sb.trans u)) (flipEq (sb.trans d)) (same _ _) (same _ _) n e)),
      fun e => walk_sub (sb.trans u) (sb.trans d) (same _ _) (same _ _) n
      (near.mpr (walk_sub (flipEq (sb.trans t)) (flipEq (sb.trans g)) (same _ _) (same _ _) n e))⟩
end MixedBV.Internal
end
