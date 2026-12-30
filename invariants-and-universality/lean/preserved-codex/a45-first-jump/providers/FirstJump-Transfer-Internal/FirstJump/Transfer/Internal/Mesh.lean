import FirstJump.Transfer.Internal.Transport
import FirstJump.Minima.Internal.Rank
import YuTail

/-! Binary cylinders as half-open mesh cells. The rank is exactly the
published cubical binary digit accumulator. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal.Cubical
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical Computes FirstJump.Minima.Internal
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
variable {a b c d e f : Fn M} {x : Real M} {i j k m n w u v z : N M}
  {P Q : Real M → Prop}

theorem cut_eq (l : m ≤ n) : plus m (cut n m) = n := by
  obtain ⟨s,rfl⟩ := apart l
  rw [Exit.cut_plus]

theorem rankLower (x : Real M) (n k : N M) :
    stretch (rank x n) k ≤ rank x (plus n k) := by
  have t := rank_mono x (leP n k)
  rw [comm n k,stretch_assoc] at t
  rw [comm k n] at t
  exact cancel_stretch t

theorem rankLe (x : Real M) (m n a : N M) :
    stretch a n ≤ rank x (plus m n) ↔ a ≤ rank x m :=
  ⟨fun h => (total _ _).resolve_right fun u => nlt h (rank_grow _ u _),
   fun h => ll (stretch_mono _ h) (rankLower _ _ _)⟩

theorem rankLt (x : Real M) (m n a : N M) :
    rank x (plus m n) < stretch a n ↔ rank x m < a :=
  ⟨fun h => (total _ _).resolve_left fun u => nlt ((rankLe _ _ _ _).mpr u) h,
   fun h => rank_grow _ h _⟩

def window (m a b : N M) (x : Real M) := band a b (rank x m)
theorem windowR (m a b : N M) : Region M (window m a b) :=
  fun x => bandD (Num.const _) (Num.const _) (rankD x (Num.const _))
theorem windowL (m a b : N M) : Local m (window m a b) := by
  intro x y h
  unfold window
  rw [rank_agree h]
  exact id
theorem windowD (h : Inside a) (g : Inside b) (s : Inside d) :
    ChoiceDef M (fun i => window (a i) (b i) (d i)) :=
  fun i x => bandD ((FnV.fixed g).call i) ((FnV.fixed s).call i) (rankD x ((FnV.fixed h).call i))
theorem windowPC (h : Computes f a) (g : Computes f b) (s : Computes f d) :
    Check f (fun z => window (a (lo z)) (b (lo z)) (d (lo z)) (sample (hi z))) := by
  have q := rankPC ident.right (h.ap ident.left)
  exact (Check.le (g.ap ident.left) q).both (Check.lt q ((g.add s).ap ident.left))

def refineAt (n i a : N M) := stretch a (cut n i)
theorem refineD {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
    (u : Num A i) (v : Num A j) (z : Num A k) :
    Num A (fun t => refineAt (i t) (j t) (k t)) := stretchD z (u.cut v)
theorem refineIn (n : N M) (u : Inside a) (v : Inside b) :
    Inside (fun i => refineAt n (a i) (b i)) := by
  let z := Num.norm (V.root M)
  exact graph_exists (refineD (Num.const _) ((FnV.fixed u).call z) ((FnV.fixed v).call z))

theorem window_refine (h : m ≤ n) (a b : N M) (x : Real M) :
    window m a b x ↔ band (refineAt n m a) (refineAt n m b) (rank x n) := by
  obtain ⟨k,rfl⟩ := apart h
  unfold window band refineAt
  rw [Exit.cut_plus,← stretch_add,rankLe,rankLt]

/-- The set of ticks in an internally clopen set. -/
def ticks (P : Real M → Prop) (n z : N M) := ∃ r, P r ∧ rank r n = z

theorem ticksL (h : Region M P) (n : N M) : LocalPred M (ticks P n) := by
  intro Γ A i t
  apply D.exR
  let x := RV.view (V.last A)
  exact (h x).and ((rankD x (Num.const _)).eq t.up)
theorem ticksB (P : Real M → Prop) (n : N M) : Bounded (ticks P n) := by
  refine ⟨pow n,?_⟩
  rintro z ⟨r,_,rfl⟩
  exact rank_bound _ _

theorem ticksC (h : Region M P) (n : N M) : Card (ticks P n) (size P n) := by
  apply (size_card h n).map (f:=fun w => rank (sample w) n)
    (rankPC (o:=bit (view M M.empty)) ident (kon _)).1
  · rintro u v ⟨a,rfl,_⟩ ⟨b,rfl,_⟩ h
    exact ((level_iff n _).mp ⟨a,rfl⟩).trans ((rank_inj h).trans ((level_iff n _).mp ⟨b,rfl⟩).symm)
  intro z
  constructor
  · rintro ⟨r,t,rfl⟩
    exact ⟨_,⟨r,rfl,t⟩,(rank_agree (agreeCyl (sample_mem (Cyl r n)))).symm⟩
  rintro ⟨_,⟨r,rfl,t⟩,h⟩
  exact ⟨r,t,(rank_agree (agreeCyl (sample_mem (Cyl r n)))).trans h⟩

theorem all_ticks (h : z < pow n) : ∃ x : Real M, rank x n = z := by
  have c := ticksC (P:=fun _ : Real M => True) (fun _ => (D.no _).neg.congr (fun _ => by simp)) n
  have g : slice (fun _ : Real M => True) n = Level n := by
    funext w; apply propext
    exact ⟨fun ⟨x,e,_⟩ => ⟨x,e⟩,fun ⟨x,e⟩ => ⟨x,e,trivial⟩⟩
  rw [size,g,(level_count n).value] at c
  apply Classical.byContradiction
  intro t
  exact ir _ (card_less c (card_initial _) (fun _ ⟨x,_,e⟩ => e ▸ rank_bound x n)
    h (fun ⟨x,_,e⟩ => t ⟨x,e⟩))

theorem window_size (h : plus u v ≤ pow m) : size (window m u v) m = v := by
  have c := ticksC (windowR m u v) m
  have g : ticks (window m u v) m = band u v := by
    funext z; apply propext
    constructor
    · rintro ⟨x,t,rfl⟩
      exact t
    intro t
    obtain ⟨x,rfl⟩ := all_ticks (tll t.2 h)
    exact ⟨x,t,rfl⟩
  rw [g] at c
  exact c.eq (card_band _ _)

theorem window_size_le (m u v : N M) : size (window m u v) m ≤ v := by
  apply (ticksC (windowR m u v) m).subset (card_band u v)
  rintro z ⟨x,t,rfl⟩
  exact t

end FirstJump.Transfer.Internal
