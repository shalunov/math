import RR.ModelA43
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}

/-- A table of dyadic numerators. The stage is the denominator exponent. -/
abbrev Table (M : Model.{u}) := N M → Fn M

def Effective (B : Real M) (F : Table M) :=
  Computes (bit B) (fun i => F (lo i) (hi i))

variable {F : Table M}

theorem Effective.read (f : Effective B F) (u : Computes (bit B) a) (r : Computes (bit B) b) :
    Computes (bit B) (fun i => F (a i) (b i)) :=
  (Computes.ap f (u.pair r)).cong fun _ => by simp

theorem Effective.atD (f : Effective B F) (u : Num A i) (r : Num A j) :
    Num A (fun z => F (i z) (j z)) := by
  simpa only [lo_cp,hi_cp] using (FnV.fixed f.1).call (u.cp r)

theorem stretchPC (u : Computes o a) (r : Computes o b) :
    Computes o (fun i => stretch (a i) (b i)) :=
  loop (s:=fun _ _ t => plus t t) r u (ident.right.right.add ident.right.right)

/-- Open dyadic cuts compare suprema without deciding equality at a finite stage. -/
def Above (F : Table M) (x p q : N M) :=
  ∃ s, stretch p s < stretch (F x s) q
def Dominates (F : Table M) (x y : N M) :=
  ∀ p q, Above F y p q → Above F x p q

theorem above_mono (f : Above F x p q) {r k : N M} (l : stretch r q ≤ stretch p k) :
    Above F x r k := by
  obtain ⟨s,h⟩ := f
  refine ⟨s,?_⟩
  have u := llt (stretch_mono s l) (by rw [stretch_swap]; exact stretch_lt k h)
  rw [stretch_swap r,stretch_swap (F x s)] at u
  exact (total _ _).resolve_left (fun t => nlt (stretch_mono q t) u)

theorem dominates_total (F : Table M) (x y : N M) :
    Dominates F x y ∨ Dominates F y x := by
  by_cases h : Dominates F x y
  · exact .inl h
  right
  intro p q hp
  apply Classical.byContradiction
  intro e
  apply h
  intro a b ha
  rcases total (stretch a q) (stretch p b) with l|l
  · exact above_mono hp l
  exact (e (above_mono ha (.inr l))).elim

theorem Dominates.chain (u : Dominates F x y) (v : Dominates F y z) : Dominates F x z :=
  fun _ _ h => u _ _ (v _ _ h)

/-- Decreasing mass, then increasing canonical word code. -/
def Precedes (F : Table M) (n v w : N M) :=
  Dominates F (cp n v) (cp n w) ∧ (¬ v ≤ w → ¬ Dominates F (cp n w) (cp n v))

theorem precedes_total (F : Table M) (n v w : N M) :
    Precedes F n v w ∨ Precedes F n w v := by
  by_cases e : Dominates F (cp n v) (cp n w)
  · rcases total v w with l|l
    · exact .inl ⟨e,fun p => (p l).elim⟩
    by_cases u : Dominates F (cp n w) (cp n v)
    · exact .inr ⟨u,fun p => (p (.inr l)).elim⟩
    exact .inl ⟨e,fun _ => u⟩
  exact .inr ⟨(dominates_total _ _ _).resolve_left e,fun _ => e⟩

theorem Precedes.chain (u : Precedes F n x y) (v : Precedes F n y z) :
    Precedes F n x z := by
  refine ⟨u.1.chain v.1,fun h l => h (ll (b:=y) ?_ ?_)⟩
  · exact not_not.mp (fun q => u.2 q (v.1.chain l))
  · exact not_not.mp (fun q => v.2 q (l.chain u.1))

theorem Precedes.anti (u : Precedes F n x y) (v : Precedes F n y x) : x = y :=
  IU823FO.anti (not_not.mp (fun q => u.2 q v.1)) (not_not.mp (fun q => v.2 q u.1))

theorem Effective.dom (f : Effective B F) (u : Computes (bit B) a) (v : Computes (bit B) b) :
    Check (bit (jump (jump B))) (fun i => Dominates F (a i) (b i)) := by
  let T := fun i j t => ¬ (stretch (lo j) (hi (hi j)) <
    stretch (F (b i) (hi (hi j))) (lo (hi j)) ∧
    ¬ stretch (lo j) t < stretch (F (a i) t) (lo (hi j)))
  have d : Check (bit B) (fun i => T (lo (lo i)) (hi (lo i)) (hi i)) := by
    let y := ident (o:=bit B) |>.left.right
    let x := ident (o:=bit B) |>.left.left
    let s := y.right.right
    let r := Check.lt (stretchPC y.left s) (stretchPC (f.read (v.ap x) s) y.right.left)
    let k := Check.lt (stretchPC y.left ident.right)
      (stretchPC (f.read (u.ap x) ident.right) y.right.left)
    exact (r.both k.neg).neg
  have l := jump_query (P:=fun i t => T (lo i) (hi i) t) d
  apply (jump_query (P:=fun i j => ¬ ∃ t, T i j t) l.neg).neg.congr
  intro i
  constructor
  · intro h p q e
    obtain ⟨s,r⟩ := e
    obtain ⟨t,g⟩ := not_not.mp (fun w => h ⟨cp p (cp q s),w⟩)
    simp only [T,lo_cp,hi_cp] at g
    exact ⟨t,not_not.mp (fun a => g ⟨r,a⟩)⟩
  rintro h ⟨j,k⟩
  apply k
  by_cases e : stretch (lo j) (hi (hi j)) < stretch (F (b i) (hi (hi j))) (lo (hi j))
  · obtain ⟨t,l⟩ := h _ _ ⟨_,e⟩
    exact ⟨t,fun p => p.2 l⟩
  exact ⟨0,fun p => e p.1⟩

theorem Effective.prec (f : Effective B F) (r : Computes (bit B) a)
    (u : Computes (bit B) b) (v : Computes (bit B) c) :
    Check (bit (jump (jump B))) (fun i => Precedes F (a i) (b i) (c i)) := by
  have l : Check (bit (jump (jump B))) (fun i => b i ≤ c i) :=
    Computes.trans ((le_jump B).trans (le_jump _)) (Check.le u v)
  let p := f.dom (r.pair u) (r.pair v)
  let q := f.dom (r.pair v) (r.pair u)
  exact (p.both (l.neg.both q).neg).congr fun _ =>
    ⟨fun h => ⟨h.1,fun a b => h.2 ⟨a,b⟩⟩,fun h => ⟨h.1,fun t => h.2 t.1 t.2⟩⟩

def Initial (F : Table M) (n w v : N M) := Level n v ∧ Precedes F n v w
def rank (F : Table M) (n w : N M) := count (Initial F n w)
def orderCode (F : Table M) (n : N M) := IU823FO.tab (S (lastWord n)) (rank F n)

theorem Effective.initialPC (f : Effective B F) (r : Computes (bit B) a)
    (u : Computes (bit B) b) (v : Computes (bit B) c) :
    Check (bit (jump (jump B))) (fun i => Initial F (a i) (b i) (c i)) := by
  have l : Check (bit (jump (jump B))) (fun i => Level (a i) (c i)) :=
    Computes.trans ((le_jump B).trans (le_jump _)) (levelPC r v)
  exact l.both (f.prec r v u)

theorem Effective.initial (f : Effective B F) (n w : N M) : LocalPred M (Initial F n w) :=
  (f.initialPC (kon n) (kon w) ident).localPred
theorem Effective.card (f : Effective B F) (n w : N M) : Card (Initial F n w) (rank F n w) :=
  finite_level (f.initial n w) fun _ a => a.1
theorem Effective.rankPC (f : Effective B F) (r : Computes (bit B) a)
    (u : Computes (bit B) b) :
    Computes (bit (jump (jump B))) (fun i => rank F (a i) (b i)) :=
  countLevelPC (T:=fun i => Initial F (a i) (b i))
    (f.initialPC (r.ap ident.left) (u.ap ident.left) ident.right)
    (Computes.trans ((le_jump B).trans (le_jump _)) r) (fun _ _ h => h.1)
theorem Effective.code (f : Effective B F) :
    Computes (bit (jump (jump B))) (orderCode F) :=
  Computes.tab (r:=rank F) (lastWordPC ident).succ (f.rankPC ident.left ident.right)
theorem Effective.decode (f : Effective B F) (l : Level n w) :
    look (orderCode F n) w = rank F n w :=
  look_tab (f.rankPC (kon n) ident).1 (ltS.mpr (level_le _ _ l))

theorem Effective.rankBounds (f : Effective B F) (l : Level n w) :
    1 ≤ rank F n w ∧ rank F n w ≤ pow n := by
  have c := f.card n w
  refine ⟨?_,c.subset (level_count n) (fun _ h => h.1)⟩
  apply (Card.one (P:=fun i => i = w) (a:=w) (fun _ => Iff.rfl)).subset c
  rintro _ rfl
  exact ⟨l,(precedes_total F n _ _).elim id id⟩

theorem Effective.rankStrict (f : Effective B F) (l : Level n w)
    (p : Precedes F n v w) (ne : v ≠ w) :
    rank F n v < rank F n w := by
  have e : ¬ Initial F n v w := fun t => ne (p.anti t.2)
  have c := (f.card n v).insert (Q:=fun x => Initial F n v x ∨ x = w) e (fun _ => Iff.rfl)
  apply Sle.mp (c.subset (f.card n w) ?_)
  rintro _ (⟨u,h⟩|rfl)
  · exact ⟨u,h.chain p⟩
  exact ⟨l,(precedes_total F n _ _).elim id id⟩

def Ordering (n g : N M) :=
  (∀ w, Level n w → 1 ≤ look g w ∧ look g w ≤ pow n) ∧
    ∀ v w, Level n v → Level n w → look g v = look g w → v = w

theorem Effective.ordering (f : Effective B F) (n : N M) : Ordering n (orderCode F n) := by
  constructor
  · intro w l
    rw [f.decode l]
    exact f.rankBounds l
  intro v w l r e
  rw [f.decode l,f.decode r] at e
  apply Classical.byContradiction
  intro ne
  rcases precedes_total F n v w with u|u
  · exact ne_of_lt (f.rankStrict r u ne) e
  exact ne_of_lt (f.rankStrict l u (Ne.symm ne)) e.symm

end MartinLR.Weighted
