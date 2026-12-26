import MixedRaw
/-! Arrows on arbitrary names can be analyzed by local coordinates.
The reverse matching and distance tests use the two ambient graphs. -/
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


variable {X Y : Graph P r} {m : Mode r}
variable {f : DeltaCount.Stage r → DeltaCount.Stage r → PosetRO P}
variable {i j k l : DeltaCount.Stage r}
variable {x y x' y' E : Name (PosetRO P)} {a b : PosetRO P}

structure Piece (X Y : Graph P r) (f : V → V → B) (x y : N) (a : B) (i j : V) : Prop where
  atRow : a ≤ f i j
  left : a ≤ X.pts.live i
  right : a ≤ Y.pts.live j
  src : a ≤ beq x (X.pts.val i)
  dst : a ≤ beq y (Y.pts.val j)

theorem Piece.cut (p : Piece X Y f x y a i j) (s : b ≤ a) : Piece X Y f x y b i j :=
  ⟨s.trans p.atRow,s.trans p.left,s.trans p.right,s.trans p.src,s.trans p.dst⟩

theorem pieces (e : c ≤ beq E (relation X Y f)) (hf : Supported c X Y f)
    (ha : a ≤ c) (h : a ≤ mem (pair x y) E)
    (step : ∀ (i j : V) (t : B), t ≤ a → Piece X Y f x y t i j → t ≤ b) : a ≤ b := by
  have h' := transport (same _ _) (ha.trans e) h
  rw [relation_mem] at h'
  refine casesOnJoin h' fun i t ht hit => casesOnJoin hit fun j s hs hij => ?_
  have hr := hij.trans (inf_le_left.trans inf_le_left)
  exact step i j s (hs.trans ht) ⟨hr,hr.trans ((hf i j).trans (inf_le_left.trans inf_le_right)),
    hr.trans ((hf i j).trans inf_le_right),hij.trans (inf_le_left.trans inf_le_right),
    hij.trans inf_le_right⟩

def OneOne (c : B) (E : N) : Prop :=
  ∀ (a : B), a ≤ c → ∀ x y x' y' : N, a ≤ mem (pair x y) E → a ≤ mem (pair x' y') E →
    (a ≤ beq x x' ↔ a ≤ beq y y')

theorem piece_match (p : Piece X Y f x y a i j) (q : Piece X Y f x' y' a k l)
    (h : a ≤ c)
    (single : ∀ x i j, i ≠ j → c ⊓ f x i ⊓ f x j = ⊥)
    (inj : ∀ x y i, x ≠ y → c ⊓ f x i ⊓ f y i = ⊥) :
    a ≤ beq x x' ↔ a ≤ beq y y' := by
  constructor
  · intro e
    by_cases t : i = k
    · subst k
      by_cases s : j = l
      · subst l; exact chain p.dst (flipEq q.dst)
      · exact ((le_inf (le_inf h p.atRow) q.atRow).trans_eq (single i j l s)).trans bot_le
    · exact ((le_inf (le_inf p.left q.left) (chain (flipEq p.src) (chain e q.src))).trans
        (X.pts.sep i k t)).trans bot_le
  · intro e
    by_cases s : j = l
    · subst l
      by_cases t : i = k
      · subst k; exact chain p.src (flipEq q.src)
      · exact ((le_inf (le_inf h p.atRow) q.atRow).trans_eq (inj i k j t)).trans bot_le
    · exact ((le_inf (le_inf p.right q.right) (chain (flipEq p.dst) (chain e q.dst))).trans
        (Y.pts.sep j l s)).trans bot_le

theorem one_one (e : c ≤ beq E (relation X Y f)) (hf : Supported c X Y f)
    (single : ∀ x i j, i ≠ j → c ⊓ f x i ⊓ f x j = ⊥)
    (inj : ∀ x y i, x ≠ y → c ⊓ f x i ⊓ f y i = ⊥) : OneOne c E := by
  intro a ha x y z w hx hz
  constructor
  · intro h
    refine pieces e hf ha hx fun i j t ht p =>
      pieces e hf (ht.trans ha) (ht.trans hz) fun k l s hs q => ?_
    exact (piece_match (p.cut hs) q (hs.trans (ht.trans ha)) single inj).mp (hs.trans (ht.trans h))
  · intro h
    refine pieces e hf ha hx fun i j t ht p =>
      pieces e hf (ht.trans ha) (ht.trans hz) fun k l s hs q => ?_
    exact (piece_match (p.cut hs) q (hs.trans (ht.trans ha)) single inj).mpr (hs.trans (ht.trans h))

theorem Graph.link (G : Graph P r) (hi : a ≤ G.pts.live i) (hj : a ≤ G.pts.live j)
    (hx : a ≤ beq x (G.pts.val i)) (hy : a ≤ beq y (G.pts.val j)) :
    a ≤ mem (pair x y) G.edges ↔ a ≤ G.mat.bit i j := by
  rw [← G.edge hi hj]
  exact ⟨transport (pair_congr hx hy) (same _ _),
    transport (pair_congr (flipEq hx) (flipEq hy)) (same _ _)⟩

theorem Graph.metric (G : Graph P r) (hi : a ≤ G.pts.live i) (hj : a ≤ G.pts.live j)
    (hx : a ≤ beq x (G.pts.val i)) (hy : a ≤ beq y (G.pts.val j)) (n : ℕ) :
    a ≤ walk G.vertices G.edges n x y ↔ a ≤ Wood.nearBy G.mat.bit n i j := by
  rw [← G.atMost hi hj]
  exact ⟨walk_sub (same _ _) (same _ _) hx hy n,
    walk_sub (same _ _) (same _ _) (flipEq hx) (flipEq hy) n⟩

theorem in_context {e g : B} (le : a ≤ c) (eq : c ⊓ e = c ⊓ g) : a ≤ e ↔ a ≤ g :=
  ⟨fun h => ((le_inf le h).trans_eq eq).trans inf_le_right,
    fun h => ((le_inf le h).trans_eq eq.symm).trans inf_le_right⟩

theorem piece_signs (p : Piece X Y f x y a i j) (q : Piece X Y f x' y' a k l)
    (h : a ≤ c) (ok : m.Preserves c X.mat Y.mat f) :
    (a ≤ mem (pair x x') X.edges ↔ a ≤ mem (pair y y') Y.edges) ∧
    (m.iso → ∀ n, a ≤ walk X.vertices X.edges n x x' ↔ a ≤ walk Y.vertices Y.edges n y y') := by
  have sub := le_inf (le_inf h p.atRow) q.atRow
  refine ⟨(X.link p.left q.left p.src q.src).trans ((in_context sub (ok.signs i k j l)).trans
    (Y.link p.right q.right p.dst q.dst).symm),?_⟩
  intro iso n
  exact (X.metric p.left q.left p.src q.src n).trans
    ((in_context sub (ok.paths iso i k j l n)).trans (Y.metric p.right q.right p.dst q.dst n).symm)

def adjacent (U D x z : N) : B := mem z U ⊓ mem (pair x z) D
def Back (a : B) (U D x T H y R : N) : Prop :=
  OneOne a R ∧ ∀ z, a ⊓ adjacent T H y z ≤ ⨆ w, adjacent U D x w ⊓ mem (pair z w) R

theorem piece_back (p : Piece X Y f x y a i j) (h : a ≤ c)
    (ok : m.Preserves c X.mat Y.mat f) (val : m.val) :
    ∃ R, Back a X.vertices X.edges x Y.vertices Y.edges y R := by
  obtain ⟨g,ht,hi,hu⟩ := ok.reverse val i j
  let r' (k l : V) := a ⊓ Y.mat.bit j k ⊓ (g k l ⊓ X.mat.bit i l)
  have hg : Supported a Y X r' := fun k l =>
    le_inf (le_inf (inf_le_left.trans inf_le_left)
      (inf_le_left.trans (inf_le_right.trans (Y.right j k))))
      (inf_le_right.trans (inf_le_right.trans (X.right i l)))
  have sub := le_inf h p.atRow
  have s (k l : V) : r' k l ≤ g k l := inf_le_right.trans inf_le_left
  refine ⟨relation Y X r',one_one (same _ _) hg (fun k l t ne => bot_unique
    ((inf_le_inf (inf_le_inf sub (s k l)) (s k t)).trans (hu k l t ne).le))
    (fun k l t ne => bot_unique ((inf_le_inf (inf_le_inf sub (s k t)) (s l t)).trans
      (hi k l t ne).le)),?_⟩
  intro z
  have idx : a ⊓ adjacent Y.vertices Y.edges y z ≤ Y.zone ⊓ mem z Y.vertices :=
    le_inf (inf_le_left.trans (p.right.trans (Y.pts.bound j))) (inf_le_right.trans inf_le_left)
  rw [Y.pts.exactMem] at idx
  refine casesOnJoin idx fun k b hb hk => ?_
  have edge := (Y.link (hb.trans (inf_le_left.trans p.right)) (hk.trans inf_le_left)
    (hb.trans (inf_le_left.trans p.dst)) (hk.trans inf_le_right)).mp
      (hb.trans (inf_le_right.trans inf_le_right))
  have ba := hb.trans inf_le_left
  refine casesOnJoin ((le_inf (ba.trans sub) edge).trans (ht k)) fun l t et el =>
    le_iSup_of_le (X.pts.val l) (le_inf (le_inf ?_ ?_) ?_)
  · exact el.trans (inf_le_right.trans ((X.right i l).trans (X.pts.member l)))
  · exact (X.link (et.trans (ba.trans p.left))
      (el.trans (inf_le_right.trans (X.right i l))) (et.trans (ba.trans p.src))
      (same _ _)).mpr (el.trans inf_le_right)
  · rw [relation_mem]
    exact le_iSup_of_le k (le_iSup_of_le l (le_inf (le_inf
      (le_inf (le_inf (et.trans ba) (et.trans edge)) el) (et.trans (hk.trans inf_le_right)))
      (same _ _)))
end MixedBV.Internal
end
