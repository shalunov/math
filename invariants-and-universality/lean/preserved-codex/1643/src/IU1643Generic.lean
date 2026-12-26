import IU1643Hull

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

open FOL
def encode (α : Type) : α ↪ V :=
  ((Cardinal.eq.mp (label_card #α).symm).some.toEmbedding).trans (labelCode #α)

def decode (α : Type) [Nonempty α] : V → α := Function.invFun (encode α)

theorem decode_encode {α : Type} [Nonempty α] (x : α) : decode α (encode α x) = x :=
  Function.leftInverse_invFun (encode α).injective x

def codes (S : Set P) : V := ZFSet.range (fun p : S => encode P p.val)

theorem mem_codes (p : P) (S : Set P) : encode P p ∈ codes S ↔ p ∈ S := by
  rw [codes,ZFSet.mem_range]
  constructor
  · rintro ⟨q,h⟩
    exact (encode P).injective h ▸ q.property
  · exact fun h => ⟨⟨p,h⟩,rfl⟩

def orderCode (D : Book) : V := ZFSet.range fun z : {t : P × P // Ext D ⊤ t.1 t.2} =>
  ZFSet.pair (encode P z.val.1) (encode P z.val.2)

theorem mem_order (D : Book) (p q : P) :
    ZFSet.pair (encode P p) (encode P q) ∈ orderCode D ↔ Ext D ⊤ p q := by
  simp only [orderCode,ZFSet.mem_range,ZFSet.pair_inj,(encode P).injective.eq_iff]
  constructor
  · rintro ⟨z,h,g⟩
    rw [← h,← g]
    exact z.property
  · exact fun h => ⟨⟨(p,q),h⟩,rfl,rfl⟩

def GroundP (M : Set V) : Set P := (encode P) ⁻¹' M

/-- A filter on the actual trace of the coded order, meeting every
dense subset in the countable model. Density is tested in that trace. -/
structure Generic (D : Book) (M : Set V) (G : Set P) : Prop where
  sub : G ⊆ GroundP M
  nonempty : G.Nonempty
  weaker : ∀ p ∈ G, ∀ q ∈ GroundP M, Ext D ⊤ p q → q ∈ G
  directed : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, Ext D ⊤ r p ∧ Ext D ⊤ r q
  meet : ∀ d ∈ M, (∀ p ∈ GroundP M, ∃ q ∈ GroundP M,
    Ext D ⊤ q p ∧ encode P q ∈ d) → ∃ p ∈ G, encode P p ∈ d

def select (D : Book) (p : P) (d : V) : P :=
  if h : ∃ q, Ext D ⊤ q p ∧ encode P q ∈ d then h.choose else p

theorem selected (D : Book) (p : P) (d : V) :
    Ext D ⊤ (select D p d) p ∧
    ((∃ q, Ext D ⊤ q p ∧ encode P q ∈ d) → encode P (select D p d) ∈ d) := by
  unfold select
  split
  · next h => exact ⟨h.choose_spec.1,fun _ => h.choose_spec.2⟩
  · next h => exact ⟨refl ..,fun a => False.elim (h a)⟩

def pickRule (D : Book) (l : List V) : Set V :=
  {encode P (select D (decode P (l.getD 0 ∅)) (l.getD 1 ∅))}

theorem pick_closed {D : Book} {M : Set V} (h : ClosedUnder M (pickRule D))
    {p : P} (hp : p ∈ GroundP M) {d : V} (hd : d ∈ M) : select D p d ∈ GroundP M := by
  have e : elem M [encode P p,d] := by
    change encode P p ∈ M at hp
    simp [elem,hp,hd]
  have z := h _ e (Set.mem_singleton _)
  change encode P (select D p d) ∈ M
  simpa only [List.getD_cons_succ,List.getD_cons_zero,decode_encode] using z

theorem generic_exists {D : Book} {M : Set V}
    (small : M.Countable) (zero : (0 : P) ∈ GroundP M) (h : ClosedUnder M (pickRule D)) :
    ∃ G, Generic D M G := by
  obtain ⟨d,eqd⟩ := small.exists_eq_range ⟨_,zero⟩
  let a : ℕ → P := Nat.rec 0 (fun n p => select D p (d n))
  have ha (n : ℕ) : a n ∈ GroundP M := by
    induction n with
    | zero => exact zero
    | succ n ih => exact pick_closed h ih (eqd.symm ▸ Set.mem_range_self n)
  have dec {m n : ℕ} (e : m ≤ n) : Ext D ⊤ (a n) (a m) := by
    induction e with
    | refl => exact refl ..
    | step e ih => exact trans (selected D _ _).1 ih
  let G : Set P := {p | p ∈ GroundP M ∧ ∃ n, Ext D ⊤ (a n) p}
  have mem (n : ℕ) : a n ∈ G := ⟨ha n,n,refl ..⟩
  refine ⟨G,⟨fun _ hp => hp.1,⟨_,mem 0⟩,?_,?_,?_⟩⟩
  · rintro p ⟨_,n,e⟩ q hq w
    exact ⟨hq,n,trans e w⟩
  · rintro p ⟨_,m,e⟩ q ⟨_,n,w⟩
    exact ⟨_,mem (max m n),trans (dec (le_max_left ..)) e,trans (dec (le_max_right ..)) w⟩
  · intro s hs dense
    obtain ⟨n,rfl⟩ := (show s ∈ Set.range d by rwa [← eqd])
    obtain ⟨q,_,e,w⟩ := dense _ (ha n)
    exact ⟨_,mem (n+1),(selected D (a n) (d n)).2 ⟨q,e,w⟩⟩

structure Ground (D : Book) (M : Set V) (G : Set P) : Prop where
  small : M.Countable
  elementary : Elementary M
  axioms : ModelsGround M
  conditions : codes Set.univ ∈ M
  relation : orderCode D ∈ M
  picks : ClosedUnder M (pickRule D)
  generic : Generic D M G

theorem Ground.meets {D : Book} {M : Set V} {G : Set P} (g : Ground D M G)
    {S : Set P} (h : codes S ∈ M) (dense : ∀ p, ∃ q, Ext D ⊤ q p ∧ q ∈ S) :
    ∃ q ∈ G, q ∈ S := by
  have d (p : P) (hp : p ∈ GroundP M) :
      ∃ q ∈ GroundP M, Ext D ⊤ q p ∧ encode P q ∈ codes S := by
    obtain ⟨r,hr,e⟩ := dense p
    have t := selected D p (codes S)
    exact ⟨_,pick_closed g.picks hp h,t.1,t.2 ⟨r,hr,(mem_codes ..).mpr e⟩⟩
  obtain ⟨q,hq,e⟩ := g.generic.meet _ h d
  exact ⟨q,hq,(mem_codes ..).mp e⟩

theorem ground_with (g : GCH) (D : Book) (r : Rule) (hr : FiniteArity r)
    (S : Set V) (s : S.Countable) :
    ∃ M G, Ground D M G ∧ S ⊆ M ∧ ClosedUnder M r := by
  let A := insert (encode P 0) (insert (codes Set.univ) (insert (orderCode D) S))
  obtain ⟨M,small,sub,c,e⟩ := countable_elementary
    (fun l => r l ∪ pickRule D l) (fun l => (hr l).union (Set.countable_singleton _))
    A (((s.insert _).insert _).insert _)
  have h : ClosedUnder M (pickRule D) := fun l hl _ hx => c l hl (Or.inr hx)
  obtain ⟨G,f⟩ := generic_exists small (sub (Or.inl rfl)) h
  exact ⟨M,G,⟨small,e,ground_model g e,sub (Or.inr (Or.inl rfl)),
    sub (Or.inr (Or.inr (Or.inl rfl))),h,f⟩,
    fun _ hx => sub (Or.inr (Or.inr (Or.inr hx))),fun l hl _ hx => c l hl (Or.inl hx)⟩

end
end InvariantsUniversality.FixedMoving.Iteration
