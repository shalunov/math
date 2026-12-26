import IU822ZF
import IU822Games

/-!
The model-side unary step of Corollary 3.2.4. All sets, maps, orders,
supports and natural numbers here belong to the same membership structure.
The only determinacy-dependent input is the indicated consequence of §3.1.1.
-/

open FirstOrder FirstOrder.Language IU822Internal IU822Internal.SyntaxZF
namespace IU324.Internal
universe u
variable {M : Type u} [L.Structure M]

def Maps (f A B : M) : Prop :=
  graph f A B ∧ ∀ x y, mem x A → app f x y → mem y B

def Inj (f A B : M) : Prop :=
  Maps f A B ∧ ∀ x y z, mem x A → mem y A → app f x z → app f y z → x = y

def Equinum (A B : M) : Prop :=
  ∃ f, Inj f A B ∧ ∀ y, mem y B → ∃ x, mem x A ∧ app f x y

def FiniteIn (D : M) : Prop := ∃ n, nat n ∧ Equinum n D

/-- A subset of a set admitting an internal injection into omega.
The superset permits using the same graph when passing to subsets. -/
def SmallIn (S : M) : Prop :=
  (∀ r, mem r S → binary r) ∧ ∃ w T f, omega w ∧ sub S T ∧ Inj f T w

def Carriers (H X : M) : Prop :=
  (∀ S, mem S H ↔ SmallIn S) ∧
  (∀ S, mem S X ↔ (∀ r, mem r S → binary r) ∧ ∃ w, omega w ∧ Equinum S w)

def WellOrdered (I R : M) : Prop :=
  (∀ p, mem p R → ∃ x y, mem x I ∧ mem y I ∧ orderedPair p x y) ∧
  (∀ x, mem x I → ¬ app R x x) ∧
  (∀ x y z, mem x I → mem y I → mem z I → app R x y → app R y z → app R x z) ∧
  (∀ x y, mem x I → mem y I → x = y ∨ app R x y ∨ app R y x) ∧
  (∀ J, sub J I → (∃ x, mem x J) → ∃ x, mem x J ∧ ∀ y, mem y J → ¬ app R y x)

/-- An actual output column on the indexed rows and one further row
is bottom or a finite meet of input columns, possibly the empty meet. -/
def ClosedColumns (H d : M) : Prop :=
  ∀ D z, sub D H → FiniteIn D → mem z H → ∀ w : M,
    (∀ S T, (mem S D ∨ S = z) → app d S T → ¬ mem w T) ∨
    ∃ F, FiniteIn F ∧ (∀ r, mem r F → binary r) ∧
      ∀ S T, (mem S D ∨ S = z) → app d S T → (mem w T ↔ sub F S)

/-- The blocks form a single internal graph on the finite subsets of C.
The values are disjoint, including the block with empty support. -/
def FreeBlocks (H h d : M) : Prop :=
  ∃ K B P, (∀ F, mem F K ↔ FiniteIn F ∧ ∀ r, mem r F → binary r) ∧
    Maps P K B ∧
    (∀ F G U V w, mem F K → mem G K → app P F U → app P G V →
      mem w U → mem w V → F = G) ∧
    ∀ S T W, mem S H → app d S T → app h T W → ∀ w,
      mem w W ↔ ∃ F U, mem F K ∧ sub F S ∧ app P F U ∧ mem w U

/-- Prior theorem input on a well-ordered set of arbitrary unary lists.
There is no regularity or shape hypothesis on a member of I. -/
def PriorUnary (M : Type u) [L.Structure M] : Prop :=
  M ⊨ zf → internalAD M → ∀ H X : M, Carriers H X → ∀ I R : M, WellOrdered I R →
    (∀ h, mem h I → Maps h X H) →
    ∃ d, Inj d H X ∧ ClosedColumns H d ∧ ∀ h, mem h I → FreeBlocks H h d

def Inter (D z : M) : Prop := ∀ w, mem w z ↔ ∀ S, mem S D → mem w S

theorem inter_exists (hz : M ⊨ zf) {D H X : M} (car : Carriers H X)
    (hD : sub D H) (hn : ∃ x, mem x D) : ∃ z, mem z H ∧ Inter D z := by
  obtain ⟨x, hx⟩ := hn
  let φ : L.Formula (Fin 1 ⊕ Fin 1) :=
    every ((atom v0 (.inl (.inl 0))).imp (atom (.inl (.inr 0)) v0))
  obtain ⟨z, hz'⟩ := zf_separation_formula hz φ (fun _ => D) x
  simp only [φ, every_iff, Formula.realize_imp, atom_iff, v0, Sum.elim_inl,
    Sum.elim_inr] at hz'
  have sz : sub z x := fun w hw => ((hz' w).mp hw).1
  obtain ⟨hc, w, T, f, hw, hT, hf⟩ := (car.1 x).mp (hD x hx)
  exact ⟨z, (car.1 z).mpr ⟨fun r hr => hc r (sz r hr), w, T, f, hw,
    fun r hr => hT r (sz r hr), hf⟩,
    fun r => ⟨fun hr => ((hz' r).mp hr).2, fun hr => (hz' r).mpr ⟨hr x hx, hr⟩⟩⟩

theorem singleton_order (hz : M ⊨ zf) (a : M) :
    ∃ I R, WellOrdered I R ∧ (∀ x, mem x I ↔ x = a) := by
  obtain ⟨I, hi⟩ := zf_pairing hz a a
  obtain ⟨R, hr⟩ := zf_empty hz
  have hi' : ∀ x, mem x I ↔ x = a := fun x => (hi x).trans (iff_of_eq (or_self _))
  have no : ∀ x y, ¬ app R x y := fun _ _ ⟨p, _, hp⟩ => hr p hp
  refine ⟨I, R, ⟨fun p hp => (hr p hp).elim, fun x _ => no x x,
    fun x y _ _ _ _ h => (no x y h).elim, fun x y hx hy =>
      Or.inl (((hi' x).mp hx).trans ((hi' y).mp hy).symm), ?_⟩, hi'⟩
  rintro J _ ⟨x, hx⟩
  exact ⟨x, hx, fun y _ => no y x⟩

theorem into_small {H X a : M} (car : Carriers H X) (ha : Inj a X X) : Maps a X H := by
  have s : sub X H := by
    intro S hs
    obtain ⟨hc, w, hw, f, hf, _⟩ := (car.2 S).mp hs
    exact (car.1 S).mpr ⟨hc, w, S, f, hw, fun _ h => h, hf⟩
  refine ⟨⟨?_, ha.1.1.2⟩, fun x y hx h => s y (ha.1.2 x y hx h)⟩
  intro p hp
  obtain ⟨x, y, hx, hy, h⟩ := ha.1.1.1 p hp
  exact ⟨x, y, hx, s y hy, h⟩

theorem local_columns {H X d D z T : M} (hd : Inj d H X) (hc : ClosedColumns H d)
    (hD : sub D H) (hn : ∃ x, mem x D) (hf : FiniteIn D) (hz : mem z H) (hi : Inter D z)
    (ht : app d z T) (w : M) :
    mem w T ↔ ∀ S V, mem S D → app d S V → mem w V := by
  rcases hc D z hD hf hz w with bot | ⟨F, _, _, eq⟩
  · refine ⟨fun h => (bot z T (.inr rfl) ht h).elim, fun h => ?_⟩
    obtain ⟨x, hx⟩ := hn
    obtain ⟨v, hv, _⟩ := hd.1.1.2 x (hD x hx)
    exact (bot x v (.inl hx) hv (h x v hx hv)).elim
  rw [eq z T (.inr rfl) ht]
  constructor
  · intro subz S V hs hv
    exact (eq S V (.inl hs) hv).mpr fun r hr => (hi r).mp (subz r hr) S hs
  · intro h r hr
    apply (hi r).mpr
    intro S hs
    obtain ⟨v, hv, _⟩ := hd.1.1.2 S (hD S hs)
    exact ((eq S v (.inl hs) hv).mp (h S v hs hv)) r hr

theorem output_blocks {H X a d D z T U : M} (ha : Maps a X H) (hd : Inj d H X)
    (hb : FreeBlocks H a d) (hD : sub D H) (hn : ∃ x, mem x D)
    (hz : mem z H) (hi : Inter D z) (ht : app d z T) (hu : app a T U) (w : M) :
    mem w U ↔ ∀ S V W, mem S D → app d S V → app a V W → mem w W := by
  obtain ⟨K, B, P, _, _, disj, occ⟩ := hb
  rw [occ z T U hz ht hu w]
  constructor
  · rintro ⟨F, b, hF, subz, hP, hw⟩ S V W hs hv hw'
    exact (occ S V W (hD S hs) hv hw' w).mpr
      ⟨F, b, hF, fun r hr => (hi r).mp (subz r hr) S hs, hP, hw⟩
  · intro h
    have support : ∀ S, mem S D → ∃ F b, mem F K ∧ sub F S ∧ app P F b ∧ mem w b := by
      intro S hs
      obtain ⟨v, hv, _⟩ := hd.1.1.2 S (hD S hs)
      obtain ⟨u, hu', _⟩ := ha.1.2 v (hd.1.2 S v (hD S hs) hv)
      exact (occ S v u (hD S hs) hv hu' w).mp (h S v u hs hv hu')
    obtain ⟨x, hx⟩ := hn
    obtain ⟨F, b, hF, _, hP, hw⟩ := support x hx
    refine ⟨F, b, hF, ?_, hP, hw⟩
    intro r hr
    apply (hi r).mpr
    intro S hs
    obtain ⟨G, c, hG, sG, hc, hcw⟩ := support S hs
    exact sG r (disj F G b c w hF hG hP hc hw hcw ▸ hr)

def PreservesBoth (H a d : M) : Prop :=
  ∀ D, sub D H → (∃ x, mem x D) → FiniteIn D →
    ∃ z T U, mem z H ∧ Inter D z ∧ app d z T ∧ app a T U ∧
      (∀ w, mem w T ↔ ∀ S V, mem S D → app d S V → mem w V) ∧
      (∀ w, mem w U ↔ ∀ S V W, mem S D → app d S V → app a V W → mem w W)

theorem both (hz : M ⊨ zf) {H X a d : M} (car : Carriers H X) (ha : Maps a X H)
    (hd : Inj d H X) (hc : ClosedColumns H d) (hb : FreeBlocks H a d) :
    PreservesBoth H a d := by
  intro D hD hn hf
  obtain ⟨z, hZ, hi⟩ := inter_exists hz car hD hn
  obtain ⟨T, ht, _⟩ := hd.1.1.2 z hZ
  obtain ⟨U, hu, _⟩ := ha.1.2 T (hd.1.2 z T hZ ht)
  exact ⟨z, T, U, hZ, hi, ht, hu, local_columns hd hc hD hn hf hZ hi ht,
    output_blocks ha hd hb hD hn hZ hi ht hu⟩

theorem thin_family (up : PriorUnary M) (hz : M ⊨ zf) (ad : internalAD M)
    {H X I R : M} (car : Carriers H X) (hI : WellOrdered I R)
    (hf : ∀ a, mem a I → Maps a X H) :
    ∃ d, Inj d H X ∧ ∀ a, mem a I → PreservesBoth H a d := by
  obtain ⟨d, hd, hc, hb⟩ := up hz ad H X car I R hI hf
  exact ⟨d, hd, fun a ha => both hz car (hf a ha) hd hc (hb a ha)⟩

theorem thin_arbitrary (up : PriorUnary M) (hz : M ⊨ zf) (ad : internalAD M)
    {H X a : M} (car : Carriers H X) (ha : Inj a X X) :
    ∃ d, Inj d H X ∧ PreservesBoth H a d := by
  obtain ⟨I, R, hI, hi⟩ := singleton_order hz a
  obtain ⟨d, hd, hb⟩ := thin_family up hz ad car hI
    (fun x hx => ((hi x).mp hx).symm ▸ into_small car ha)
  exact ⟨d, hd, hb a ((hi a).mpr rfl)⟩

end IU324.Internal

